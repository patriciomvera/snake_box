import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s22487 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 3219847) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772016811) (lf 1966192) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 747672313524437000) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965)) (node (node (lf 7453250302387237781643) (lf 8855446045267516456984) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131953275027628) (lf 9372080995515052818484) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430134419) (lf 792711608333107214) (lf 14430134419) (lf 14430134419)) (lf 9224480056519836713138)) (node (node (lf 117108525670547) (lf 9298077833243826683932) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937314840) (lf 1130500272888872972) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15101305037) (lf 135250937036836) (lf 15101305037) (lf 15101305037)) (lf 139104664527037)) (node (node (lf 101165338624136) (lf 123155906297886) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325175) (lf 1130531062973005892) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 130855172161606) (lf 15369543845) (lf 15369543845)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 85772107743256) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 7084369473998944649260) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710789) (lf 9076734907762302648328) (lf 59928551710789) (lf 59928551710789)) (lf 140203773485231)) (node (node (lf 1171471) (lf 9371657643955939688476) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 9298077853035035983936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364884) (lf 6789077440436839301140) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16443547829)) (node (node (lf 7822230220957885309060) (lf 105563719991326) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94905178124558540946620442) (lf 1130504671069667342) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 101166881374256) (lf 15101321431) (lf 15101321431)) (lf 9408965512754617893054)) (node (node (lf 86441664369572064459407374) (lf 1409068) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304816) (lf 1130533262801600592) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040911015) (lf 130857453863016) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 8855148807692109463576) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 131952938975276) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 5534689831825006821388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 70926084186217)) (node (node (lf 401423) (lf 7527046286976412385308) (lf 401423) (lf 401423)) (node (lf 9002839869819446395028) (lf 9372026963314640552008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 130851816718356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114783959)) (node (node (lf 118209782161559) (lf 7822203200455068467230) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 1130511268676403222) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1071953476928258096) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 6510092317) (lf 116560312827956) (lf 6510092317) (lf 6510092317)) (node (lf 1026937276964864197) (lf 1130538761970434152) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 132506789388489) (lf 3359067))) (node (node (node (lf 1122313) (lf 7379508360984463310872) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096337) (lf 8707754992490189996044) (lf 7584096337) (lf 7584096337)) (lf 132507057856721)) (node (node (lf 12013707411) (lf 7527091322972686172188) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 1130500272620437512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 129752439291926) (lf 1826971) (lf 1826971)) (lf 16510681272)) (node (node (lf 1677910025) (lf 7379562407478526738462) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 1130512369932877872) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8707800059272789360708) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8707502788712033533960) (lf 1646665) (lf 1646665)) (lf 62129722466349) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 131955623329876) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 792708309798223880) (lf 128107132035209) (lf 128107132035209)) (lf 9298240007368015970476)) (node (node (lf 5167751181) (lf 86871887822876) (lf 5167751181) (lf 5167751181)) (node (lf 1466419) (lf 9371810780636921724982) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 108861181181966) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 13724936101522781798452)) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288719513) (lf 1130517865075179532) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 107763280150566) (lf 16980353237) (lf 16980353237)) (lf 1139548161054572732)) (node (node (lf 1302683) (lf 8855392005370522796062) (lf 1302683) (lf 1302683)) (node (lf 9371810785588483047582) (lf 1130538759554515012) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 1062958372301406278) (lf 7047274567) (lf 7047274567)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 7822284272944942678060) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 130851011411976) (lf 59928551661581) (lf 59928551661581)) (lf 1144046262788374702)) (node (node (lf 783713206178758790) (lf 105563585773596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025196665124454420) (lf 123158187999296) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 91269397528596) (lf 1761367) (lf 1761367)) (lf 9298262528114529304756)) (node (node (lf 47832447000599) (lf 123155906297886) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 16845488142) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 108863462883376) (lf 14967038111) (lf 14967038111)) (lf 70927023743073)) (node (node (lf 999903581552459918) (lf 100067235512366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 16846225512) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 134156257230956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439))) (node (node (node (lf 4764917767) (lf 98966247473176) (lf 4764917767) (lf 4764917767)) (node (lf 97318524510351) (lf 98967723868206) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 6125057699778824273932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 70926084186161)) (node (node (lf 3288440841) (lf 9371720694350722990108) (lf 3288440841) (lf 3288440841)) (node (lf 31339772796951) (lf 139651667968076) (lf 31339772796951) (lf 31339772796951)) (node (lf 778315) (lf 1098959681529741332) (lf 778315) (lf 778315)) (lf 16577650871)) (node (node (lf 118209782210711) (lf 7527082316872943042590) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 1130500274633703462) (lf 4094009373) (lf 4094009373)) (node (lf 1594336947366314084) (lf 936849886153408568) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3547567)) (node (node (lf 1315106070263595045) (lf 109963377180726) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1026937276964839556) (lf 130850474541083) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449976939) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 9298239972726016966702) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353737) (lf 127552744914956) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536)) (node (node (lf 14161436819) (lf 7822284264148849655836) (lf 14161436819) (lf 14161436819)) (node (lf 105015642742935) (lf 1130517864806744072) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 91270471270436) (lf 2056395) (lf 2056395)) (lf 2072827)) (node (node (lf 3825410069) (lf 8265006123018195828766) (lf 3825410069) (lf 3825410069)) (node (lf 4228309039) (lf 1130533260654116912) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 134153572876356) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 10847144912193109417990) (lf 123158724870216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729796874311) (lf 6789068426640514777096) (lf 57729796874311) (lf 57729796874311)) (lf 110016824868412175078228012) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 138553498501216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 8707745983091911983112) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826572574767)) (node (node (lf 95118293049477) (lf 7084261378811794538524) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 131953610063926) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 936826796409225230) (lf 134704470319301) (lf 134704470319301)) (lf 16980549875)) (node (node (lf 117108525670533) (lf 9298113862040845713436) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 1130533258238197772) (lf 12953526453) (lf 12953526453)) (node (lf 16980353181) (lf 114360350015526) (lf 16980353181) (lf 16980353181)) (lf 70927023792239)) (node (node (lf 85837127663780156267462668) (lf 9298239963929923944478) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8657575993) (lf 1130531063107223622) (lf 8657575993) (lf 8657575993)) (node (lf 7986798631) (lf 129756331606096) (lf 7986798631) (lf 7986798631)) (lf 3277113))) (node (node (node (lf 11074117765) (lf 9297861658262689251352) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 9371810775139363586092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 8707908112678497615880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129856946281)) (node (node (lf 95668115988614) (lf 116558702215196) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 8265096213702441074752) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 101165002326036) (lf 135804116164807) (lf 135804116164807)) (lf 69826975031351)) (node (node (lf 87421443301523) (lf 7527046288075924013086) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 85221681659918) (lf 1466539) (lf 1466539)) (node (lf 8657838161) (lf 127555160834096) (lf 8657838161) (lf 8657838161)) (lf 70926889525313)) (node (node (lf 253977) (lf 1425454) (lf 253977) (lf 253977)) (node (lf 11953940565911115726917) (lf 16375513115) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 13282160193960349040712) (lf 135255903092846) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490125))) (node (node (node (lf 11208302727) (lf 1245208) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221903) (lf 7896026214343152943150) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 96766418878476) (lf 62127843418185) (lf 62127843418185)) (lf 111225898279995991998988336)) (node (node (lf 5436219405) (lf 7084360458003596869660) (lf 5436219405) (lf 5436219405)) (node (lf 65424767508503) (lf 139652204838996) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 101165136543766) (lf 1827037) (lf 1827037)) (lf 16577896681)) (node (node (lf 7896026205551489900690) (lf 9371756724247253647390) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559197) (lf 1130517866820010022) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 134152767569976) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 99517413499013) (lf 123157516910646) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468229558448218118) (lf 7674476113383164837896) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040943819) (lf 3514795))) (node (node (node (lf 109961364447366) (lf 7822320290746845429784) (lf 109961364447366) (lf 109961364447366)) (node (lf 7583703085) (lf 9298023803242437673012) (lf 7583703085) (lf 7583703085)) (node (lf 131956429430988) (lf 8707908114877520871436) (lf 131956429430988) (lf 131956429430988)) (lf 1085497268139327664)) (node (node (lf 46731190542357) (lf 9371810766343270563868) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 1130533257969762312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 107763145932836) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 101715094462613) (lf 7896107270340352737310) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341871) (lf 1130512370469748792) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 9003074065242245660740) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 126455515504774) (lf 1671244) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535120437257) (lf 6124994647185017716744) (lf 44535120437257) (lf 44535120437257)) (lf 139104127639725) (lf 3482023)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 139654889193596) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 114358336749576) (lf 15772262603) (lf 15772262603)) (lf 132507192090799)) (node (node (lf 918820095354028164) (lf 7895918118056491204636) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308953267) (lf 112163071557696) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 135249460641806) (lf 121510330671253) (lf 121510330671253)) (lf 16980549861)) (node (node (lf 7822122132367603810436) (lf 9298239962830412316700) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516157) (lf 137998105575436) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 130853024677926) (lf 8523620447) (lf 8523620447)) (lf 1148555360443678942)) (node (node (lf 990895282651873428) (lf 98967589650476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557171377) (lf 1130538759688732742) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257863) (lf 9003056057440805912656) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 7084261376612771282968) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 7822338316140471222316) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 7305550241306580729868) (lf 114912724033677) (lf 114912724033677)) (lf 70926084202601)) (node (node (lf 5435940877) (lf 139648446742556) (lf 5435940877) (lf 5435940877)) (node (lf 134702322458773) (lf 112163608428616) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 114359142055956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114783987)) (node (node (lf 100615985504407) (lf 9371720695450234617886) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056363) (lf 1130512368053829652) (lf 2056363) (lf 2056363)) (node (lf 15101313244) (lf 135251742343216) (lf 15101313244) (lf 15101313244)) (lf 3187075)) (node (node (lf 237593) (lf 105565196386356) (lf 237593) (lf 237593)) (node (lf 117111747322053) (lf 2056320) (lf 117111747322053) (lf 117111747322053)) (lf 16175145191) (lf 3359063))) (node (node (node (lf 13355835527) (lf 8855211858086892765208) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 9298023799943902789678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 101164465455116) (lf 7583965261) (lf 7583965261)) (lf 132507192107185)) (node (node (lf 663601) (lf 8855247889082935050268) (lf 663601) (lf 663601)) (node (lf 93696104730989123407757334) (lf 139654889193596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 891795198181949462) (lf 1810587) (lf 1810587)) (lf 16510779624)) (node (node (lf 1253401) (lf 100066161770526) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 1130534359494672422) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 7674737355146901635140) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 125356406571173) (lf 123158187999296) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661167575174) (lf 5534662808028219293704) (lf 117661167575174) (lf 117661167575174)) (lf 68727060930667) (lf 3178857))) (node (node (node (lf 9597722763) (lf 138548666662936) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849709) (lf 138550545711156) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 91268994875406) (lf 14430150867) (lf 14430150867)) (lf 16443662515)) (node (node (lf 86321931657363) (lf 112160655638556) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 85221279006728) (lf 1515577) (lf 1515577)) (node (lf 6241820749) (lf 127554355527716) (lf 6241820749) (lf 6241820749)) (lf 114852675792889672658419772)) (node (node (lf 84122707067016) (lf 8855355976573503766558) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953575583) (lf 1130537659237564472) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 9002947965552190685254) (lf 15906676933) (lf 15906676933)) (lf 3457325)) (node (node (lf 11745468587) (lf 138552156323916) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 675614719486377992) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091565) (lf 3252619))))) (node (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 1053937981860438154) (lf 2064508) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128107132035269) (lf 7674638242969750470664) (lf 128107132035269) (lf 128107132035269)) (lf 9298240007368016167116)) (node (node (lf 1155085) (lf 9298239960631389061144) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 7527136373262611120182) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1089988771796639890) (lf 101164599672846) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 2007157)) (node (node (lf 86321931657349) (lf 9371864809538799108124) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719541) (lf 1130504670935449612) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 11006902308) (lf 16980386013) (lf 16980386013)) (lf 139104664395965)) (node (node (lf 237595) (lf 131951999451166) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 1130533261996294212) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 134153707094086) (lf 1892455) (lf 1892455)) (lf 3244337))) (node (node (node (lf 4630683653) (lf 6641530511643681980440) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577765) (lf 7527091331768779194412) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162629) (lf 936823497874341896) (lf 59928820162629) (lf 59928820162629)) (lf 140203773452463)) (node (node (lf 3154370575) (lf 95667980976156) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 9371864829330008408128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098995421161226388) (lf 82473304375316) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443416757)) (node (node (lf 1237015) (lf 112160789856286) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 1130511268139532302) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 828759097049808944) (lf 17114603743) (lf 17114603743)) (lf 70927023841393)) (node (node (lf 855771350710796430) (lf 123156845821996) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624272048) (lf 1130534362313244752) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577781959) (lf 135255500439656) (lf 16577781959) (lf 16577781959)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 9297870665461944008728) (lf 4764803079) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 138550008840236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117504253868195217548) (lf 81373255860236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129722695761)) (node (node (lf 663567) (lf 94568469331996) (lf 663567) (lf 663567)) (node (lf 9002857884217955877012) (lf 116561923440716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 135249863294996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17114783927)) (node (node (lf 118208171532435) (lf 8855220868584682405918) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 1130512368188047382) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 107764488110136) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 532505) (lf 123157382692916) (lf 532505) (lf 532505)) (node (lf 954875284611965060) (lf 1130534364192292972) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638241481) (lf 3391835))) (node (node (node (lf 4899151881) (lf 7527082313574408159256) (lf 4899151881) (lf 4899151881)) (node (lf 1450033) (lf 131953073193006) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 891789700623810572) (lf 123709085556937) (lf 123709085556937)) (lf 132507057856689)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 1130504670667014152) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 130851950936086) (lf 1728715) (lf 1728715)) (lf 16376463544)) (node (node (lf 3825410071) (lf 7527136360068471586846) (lf 3825410071) (lf 3825410071)) (node (lf 4362592311) (lf 1130517867491098672) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 127556503011396) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 1324087980348203014) (lf 1638472) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 44535120453701) (lf 8781289765007005958152) (lf 44535120453701) (lf 44535120453701)) (lf 68726792233005) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 138552693194836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 101164197019656) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9298226494919463764140)) (node (node (lf 42334217805837) (lf 6346391615862070296604) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 7896107283534492270646) (lf 3691421747) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 891790800135438350) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13724936101522781667380)) (node (node (lf 117108257235077) (lf 131951865233436) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526455) (lf 10403020812) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 8707745999584586399782) (lf 14832803997) (lf 14832803997)) (lf 1139548160517701820)) (node (node (lf 1269907) (lf 9298113863140357341214) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1130517868967493702) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 1071965571556163654) (lf 7047274535) (lf 7047274535)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 7822122132363240767512) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 8265006130714777223212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 134149546344456) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144046262788341934)) (node (node (lf 86871016292486) (lf 109961632350236) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 131954281152576) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 96766955749396) (lf 65426780905495) (lf 65426780905495)) (lf 2023543)) (node (node (lf 47830836371463) (lf 131951999451166) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 1130531059349127182) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 891809491833110576) (lf 17114587295) (lf 17114587295)) (lf 70927023743041)) (node (node (lf 8191210140077751713934) (lf 105564793733166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734143692805) (lf 15838961772) (lf 46734143692805) (lf 46734143692805)) (node (lf 1908841) (lf 135255768875116) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221931) (lf 7084369475098456277038) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 90169349013516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129722499121)) (node (node (lf 5435924489) (lf 7084333436405832597532) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930775) (lf 9298113888429124780108) (lf 34638441930775) (lf 34638441930775)) (node (lf 680011) (lf 90170020102166) (lf 680011) (lf 680011)) (lf 135805995245751)) (node (node (lf 118209782145159) (lf 98966650126366) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 1130504672680280102) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 127555697705016) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 1315106069726666756) (lf 112162400469046) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1630279) (lf 1130538762775740532) (lf 1630279) (lf 1630279)) (lf 7315742795) (lf 3440993))) (node (node (node (lf 83572078723204) (lf 8265006119719660945432) (lf 83572078723204) (lf 83572078723204)) (node (lf 62126769446959) (lf 7527136372163099492404) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898653896) (lf 129751768203276) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1085498367919587504)) (node (node (lf 7748434236364146507923) (lf 8265006121918684200988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 10402988040) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 96768029491236) (lf 1663131) (lf 1663131)) (lf 2089211)) (node (node (lf 31337759285257) (lf 8855301933377975222302) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 1130534360165761072) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 135253084520516) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 100617059360903) (lf 131954818023496) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 81372987424776) (lf 44535120453641) (lf 44535120453641)) (lf 139104396091627) (lf 3375473)))) (node (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 139653010145376) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747592) (lf 7674737322161552801800) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 69826438291503)) (node (node (lf 112710479093893) (lf 7526983236581629083676) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 138550679928886) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 127552879132686) (lf 117112149942421) (lf 117112149942421)) (lf 16443662549)) (node (node (lf 117110136348821) (lf 9298122869240100470812) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 1130534357749841932) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 936839990548758566) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 115457138711704186634616894)) (node (node (lf 103914386137229) (lf 9372026940224896368670) (lf 103914386137229) (lf 103914386137229)) (node (lf 8657575985) (lf 1130533262130511942) (lf 8657575985) (lf 8657575985)) (node (lf 6912794663) (lf 130855843250256) (lf 6912794663) (lf 6912794663)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 9371648634557661675544) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 7527172396562072010796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1062924287440945160) (lf 114912724082885) (lf 114912724082885)) (lf 70926084202605)) (node (node (lf 1006739465) (lf 117658213859356) (lf 1006739465) (lf 1006739465)) (node (lf 101716973625493) (lf 8855392024062220468288) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 107762072190996) (lf 118211661586583) (lf 118211661586583)) (lf 13798732086116386258998)) (node (node (lf 100615582834835) (lf 94568603549726) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 1130494775867523092) (lf 1466523) (lf 1466523)) (node (lf 12987084341976450695248) (lf 129754184122416) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70926889394241)) (node (node (lf 4362330137) (lf 123156980039726) (lf 4362330137) (lf 4362330137)) (node (lf 11953940561512800755716) (lf 16846323828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1621353597059760200) (lf 15972958318) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375445))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 105564793733166) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 8707655913298387664908) (lf 5436448841) (lf 5436448841)) (lf 111225898279994892218925104)) (node (node (lf 401417) (lf 7379508363183486566428) (lf 401417) (lf 401417)) (node (lf 65424633159703) (lf 139652339056726) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 107762206408726) (lf 1810643) (lf 1810643)) (lf 16577896633)) (node (node (lf 7896026202252887867526) (lf 7084369466302363254814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16980123837) (lf 16845684774) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 135252279214136) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 76974940848136) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040943787) (lf 3162467))) (node (node (node (lf 109961364447364) (lf 112160387203096) (lf 109961364447364) (lf 109961364447364)) (node (lf 7583834161) (lf 9371810779537410097204) (lf 7583834161) (lf 7583834161)) (node (lf 131956429430984) (lf 81373390077966) (lf 131956429430984) (lf 131956429430984)) (lf 7986913395)) (node (node (lf 46732801155093) (lf 7527172387765978988572) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 1130534357481406472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 108862657576996) (lf 6510321741) (lf 6510321741)) (lf 70926889558125)) (node (node (lf 101715094462601) (lf 9298059819944828796958) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341855) (lf 16845832248) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 114362497499206) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 126456052375686) (lf 116561923440716) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 6789077433839769534472) (lf 57729259970569) (lf 57729259970569)) (lf 139104396091621) (lf 3277173)))) (node (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 95669054717996) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 8560226073697495678984) (lf 13758980235) (lf 13758980235)) (lf 140203907735783)) (node (node (lf 918828891447050372) (lf 8264852999531353325596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1089971177462849682) (lf 7822338327135587500096) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 9530507278) (lf 134704470204565) (lf 134704470204565)) (lf 16980549845)) (node (node (lf 7822230220957885309074) (lf 94568603549726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499755) (lf 1130485979371716622) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 134151559610406) (lf 8523604055) (lf 8523604055)) (lf 1148555360443678910)) (node (node (lf 990895282651873420) (lf 105564659515436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 869299194305118384) (lf 138001997889606) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 1062963869859545168) (lf 15638257831) (lf 15638257831)) (lf 3408193))) (node (node (node (lf 1105927) (lf 7526983234382605828120) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 8855355984270085161004) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 78074720927756) (lf 130306155323533) (lf 130306155323533)) (lf 62129856913489)) (node (node (lf 122889) (lf 6420241642551826022428) (lf 122889) (lf 122889)) (node (lf 6936804533563976614036) (lf 9371864833728054919240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 936830094944108564) (lf 999917328870719638) (lf 999917328870719638)) (lf 16577880279)) (node (node (lf 118208171548823) (lf 7084333437505344225310) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 16845537300) (lf 2056347) (lf 2056347)) (node (lf 123709958095056) (lf 11812208688) (lf 123709958095056) (lf 123709958095056)) (lf 3195139)) (node (node (lf 6509797401) (lf 109963242962996) (lf 6509797401) (lf 6509797401)) (node (lf 125907840344261) (lf 1130533264412213352) (lf 125907840344261) (lf 125907840344261)) (lf 132506789404873) (lf 3408215))) (node (node (node (lf 11208417415) (lf 6641611576436974796824) (lf 11208417415) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 9371810776238875213870) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 107761535320076) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074449)) (node (node (lf 10035389090457404407816) (lf 9297969746852769595420) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 93696104730988573316399126) (lf 1130480481410842632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 114359276273686) (lf 1827027) (lf 1827027)) (lf 135256306679992)) (node (node (lf 1677910037) (lf 8855256897381701435422) (lf 1677910037) (lf 1677910037)) (node (lf 12684992669) (lf 1130537658029604902) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 108864805060676) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 125355869642884) (lf 131954281152576) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457260597382) (lf 6124958618387998687240) (lf 126457260597382) (lf 126457260597382)) (lf 68726792478797) (lf 3211625))) (node (node (node (lf 11476770955) (lf 139648178307096) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309199059) (lf 7674638246268285353998) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 99516071190675) (lf 7822338307344378200092) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558581) (lf 137997837139976) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 129753378816036) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658288700)) (node (node (lf 101165338640532) (lf 9298077834343338311710) (lf 101165338640532) (lf 101165338640532)) (node (lf 17114341567) (lf 1130512371275055172) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 936857582734803014) (lf 15906676901) (lf 15906676901)) (lf 3506477)) (node (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 90169080578056) (lf 110514274869385) (lf 110514274869385)) (lf 132507057627309) (lf 3342711))))) (node (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 2080894) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 96766150443016) (lf 114912455598217) (lf 114912455598217)) (lf 9298240007368016167084)) (node (node (lf 3020136461) (lf 9372026936926361485336) (lf 3020136461) (lf 3020136461)) (node (lf 131954281685166) (lf 105565330604086) (lf 131954281685166) (lf 131954281685166)) (node (lf 1744981) (lf 107761669537806) (lf 1744981) (lf 1744981)) (lf 68727329415253)) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107974297) (lf 1130511268005314572) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304989) (lf 96768163708966) (lf 15101304989) (lf 15101304989)) (lf 1139548161054703836)) (node (node (lf 253979) (lf 138549069316126) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 1130534361507938372) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 135253218738246) (lf 7449944167) (lf 7449944167)) (lf 3391797))) (node (node (node (lf 4630814725) (lf 7084252369413516525592) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 7527136367765052981292) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 127552476479496) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262788374758)) (node (node (lf 96217938911371) (lf 98966515908636) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 675621316556144660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461493)) (node (node (lf 30238650343447) (lf 1294366) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 1130512367651176462) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 107763951239216) (lf 15101321375) (lf 15101321375)) (lf 70927023841377)) (node (node (lf 999886538786652302) (lf 131952938975276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115490054320) (lf 1130537660848177232) (lf 106115490054320) (lf 106115490054320)) (node (lf 16577781927) (lf 15570305128) (lf 16577781927) (lf 16577781927)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 9371657641756916432920) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 139649520484396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 8707529812508821061644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129722695729)) (node (node (lf 5436219407) (lf 8855211860285916020764) (lf 5436219407) (lf 5436219407)) (node (lf 9002857885867424645268) (lf 131955086458956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 9933160468) (lf 761931) (lf 761931)) (lf 16577781975)) (node (node (lf 118209782145171) (lf 9297942726354516951070) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 16845553686) (lf 4094074925) (lf 4094074925)) (node (lf 942183) (lf 108863999754296) (lf 942183) (lf 942183)) (lf 3449251)) (node (node (lf 794649) (lf 131953475846196) (lf 794649) (lf 794649)) (node (lf 1026932878649892996) (lf 1130537662727225452) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16175145161) (lf 3318163))) (node (node (node (lf 9740205143286557491204) (lf 98966247473176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719405) (lf 138550143057966) (lf 3288719405) (lf 3288719405)) (node (lf 132505178579145) (lf 114358605185036) (lf 132505178579145) (lf 132505178579145)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 7527136358968959959068) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1130511267736879112) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 135249997512726) (lf 2056403) (lf 2056403)) (lf 1024123)) (node (node (lf 31337759301641) (lf 105563719991326) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 16845766704) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 3260709)) (node (node (lf 1324114368627269638) (lf 116561655005256) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259987013) (lf 9076437670186895654920) (lf 57729259987013) (lf 57729259987013)) (lf 110016824881924623630630988) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 131955757547606) (lf 59926672416805) (lf 59926672416805)) (node (lf 936859236700815496) (lf 7674728314962298044424) (lf 936859236700815496) (lf 936859236700815496)) (lf 9298240007367613317292)) (node (node (lf 95118293049483) (lf 6420178592157042720796) (lf 95118293049483) (lf 95118293049483)) (node (lf 3557187603) (lf 7896125297933001785398) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879316) (lf 114358739402766) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13724904574675183108148)) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639129) (lf 16845471756) (lf 12416639129) (lf 12416639129)) (node (lf 16980353229) (lf 108862791794726) (lf 16980353229) (lf 16980353229)) (lf 9335178535360133824700)) (node (node (lf 1269899) (lf 9371900839435329765406) (lf 1269899) (lf 1269899)) (node (lf 4362543153) (lf 13288824902) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 1098987169320435782) (lf 7449927719) (lf 7449927719)) (lf 3178809))) (node (node (node (lf 13221568645) (lf 8264843990133075312664) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 8855301941074556616748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827885064449117683724) (lf 135249057988616) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1144045712696983726)) (node (node (lf 95667109314694) (lf 112160655638556) (lf 95667109314694) (lf 95667109314694)) (node (lf 99517816152213) (lf 138551351017536) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 8781442893991406600212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 69826975260727)) (node (node (lf 47832447049751) (lf 138549069316126) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1130537656418992142) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 114361021104176) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 2080612377) (lf 109962840309806) (lf 2080612377) (lf 2080612377)) (node (lf 55531042086981) (lf 16846258284) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960349040712) (lf 15838740588) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391821))) (node (node (node (lf 9597689991) (lf 109961363914776) (lf 9597689991) (lf 9597689991)) (node (lf 97318524477583) (lf 100067235512366) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 8707610877302113878028) (lf 1712209) (lf 1712209)) (lf 70926084153393)) (node (node (lf 401421) (lf 95667980976156) (lf 401421) (lf 401421)) (node (lf 31339772698647) (lf 9372081008709192351820) (lf 31339772698647) (lf 31339772698647)) (node (lf 614427) (lf 7305658333195195957270) (lf 614427) (lf 614427)) (lf 135805189939383)) (node (node (lf 6715326495144419672198) (lf 8855247890182446678046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559221) (lf 1130511269750145062) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 129754720993336) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 1315106070263537668) (lf 1490998) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 56630687899719) (lf 138005219115126) (lf 56630687899719) (lf 56630687899719)) (lf 16040960235) (lf 3473761))) (node (node (node (lf 900803497552822404) (lf 8855301930079440338968) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703087) (lf 105565196386356) (lf 7583703087) (lf 7583703087)) (node (lf 123159329734856) (lf 135249326424076) (lf 123159329734856) (lf 123159329734856)) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 8855301932278463594524) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 16845438984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 792723702961012772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056435)) (node (node (lf 3825410057) (lf 9298023791147809767454) (lf 3825410057) (lf 3825410057)) (node (lf 8523341879) (lf 1130537658700693552) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 13154385988) (lf 6778560549) (lf 6778560549)) (lf 3260711)) (node (node (lf 127005875364007) (lf 138551887888456) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 8781316786604770230280) (lf 57729259986953) (lf 57729259986953)) (lf 132507057873069) (lf 3408241)))) (node (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 138554572243056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249731208) (lf 108860778528776) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13503521126143666995246)) (node (node (lf 112711552966797) (lf 86871887822876) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 139650191573046) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319253) (lf 129751902421006) (lf 134704470319253) (lf 134704470319253)) (lf 16443662517)) (node (node (lf 117110136283269) (lf 9371909845535072895004) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 1130537656284774412) (lf 12953526425) (lf 12953526425)) (node (lf 1826911) (lf 127554489745446) (lf 1826911) (lf 1826911)) (lf 115457138711704186097745982)) (node (node (lf 846763051944411276) (lf 9372080983420424912926) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788228421268288241712) (lf 1130534361642156102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040927463) (lf 134154378182736) (lf 16040927463) (lf 16040927463)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 6420178589958019465240) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301381) (lf 1071931486695702536) (lf 121510062301381) (lf 121510062301381)) (lf 62129856946257)) (node (node (lf 122893) (lf 131951865233436) (lf 122893) (lf 122893)) (node (lf 134702591025317) (lf 9298239982621621616704) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 108861583835156) (lf 135804653068487) (lf 135804653068487)) (lf 13798700558169410289718)) (node (node (lf 118207768879251) (lf 8855211861385427648542) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 1130500273425743892) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 130853695766576) (lf 123709958095056) (lf 123709958095056)) (lf 70926084087873)) (node (node (lf 532511) (lf 138550143057966) (lf 532511) (lf 532511)) (node (lf 11953940565910847266820) (lf 16846340214) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1621357445551800392) (lf 16375611508) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3391829))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 8265006131814288850990) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 8781442889593360089100) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107241)) (node (node (lf 663561) (lf 7527082315773431414812) (lf 663561) (lf 663561)) (node (lf 93696104730989123407855638) (lf 138554572243056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 8707745990788493377558) (lf 1810635) (lf 1810635)) (lf 16577798329)) (node (node (lf 7896026205551489900678) (lf 7379517371482252951582) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 1130531060959739942) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 12349079608) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 125905692565637) (lf 109964048269376) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007083520135) (lf 8707493781512778776584) (lf 127007083520135) (lf 127007083520135)) (lf 9224444023324234301610) (lf 3195235))) (node (node (node (lf 1138699) (lf 7822338305145354944536) (lf 1138699) (lf 1138699)) (node (lf 11216124835161333678124) (lf 7822320306140008218676) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080987069898653896) (lf 82472901722126) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577896691)) (node (node (lf 46732801187861) (lf 109961632350236) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1130537656016338952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 891802894763343908) (lf 8389402717) (lf 8389402717)) (lf 70926889492541)) (node (node (lf 101715094446217) (lf 7822338308443889827870) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575607) (lf 1130531062167699512) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 8560226107782356140102) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 1035927981531652230) (lf 123158993305676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 7305586267904576503816) (lf 57729796874249) (lf 57729796874249)) (lf 132507057823917) (lf 3309941)))) (node (node (node (node (lf 2483134469) (lf 3244417) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 8855220876281263800364) (lf 130303739125901) (lf 130303739125901)) (node (lf 128656552321162) (lf 8707800026287440527368) (lf 128656552321162) (lf 128656552321162)) (lf 132507192058031)) (node (node (lf 918828892453707914) (lf 8855148809891132719132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 8265060184905422045248) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 8781695092272004923406) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980549813)) (node (node (lf 7822230218758660702340) (lf 95668115193886) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516147) (lf 1130494775464869902) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 135251071254566) (lf 6376054815) (lf 6376054815)) (lf 1148555360443547838)) (node (node (lf 8117414155484147122316) (lf 109962706092076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 16846028880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 1098992666878574672) (lf 16577847527) (lf 16577847527)) (lf 3522881))) (node (node (node (lf 1006706695) (lf 86871619387416) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 9298077842039919706156) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 8707502790911056789516) (lf 130306960629957) (lf 130306960629957)) (lf 62129856913457)) (node (node (lf 3288457225) (lf 6715389547731715719196) (lf 3288457225) (lf 3288457225)) (node (lf 9002857885867424759972) (lf 139651399532616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 127553281785876) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16577880247)) (node (node (lf 100615582834823) (lf 7527055295275178770462) (lf 100615582834823) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 1130494776001740822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101313232) (lf 1044931879163985968) (lf 15101313232) (lf 15101313232)) (lf 3219847)) (node (node (lf 532509) (lf 112162266251316) (lf 532509) (lf 532509)) (node (lf 125908377247941) (lf 1130534363923857512) (lf 125908377247941) (lf 125908377247941)) (lf 15638257865) (lf 3424599))) (node (node (node (lf 13355901063) (lf 95667712540696) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 109962840309806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223433) (lf 8707745985290935238668) (lf 6510223433) (lf 6510223433)) (lf 132507192074417)) (node (node (lf 1543675923) (lf 9371756723147742019612) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1130484879457419272) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 936831194455736342) (lf 1827019) (lf 1827019)) (lf 16510779576)) (node (node (lf 13745439023113) (lf 9297978755151535980574) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 1130538757541249062) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 114362363281476) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 125356406513796) (lf 138551351017536) (lf 125356406513796) (lf 125356406513796)) (node (lf 1035945575462789254) (lf 6789041405042750504968) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 68727060930637) (lf 3228009))) (node (node (node (lf 11476787339) (lf 8855392002071987912728) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 9298239976024551850036) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 96766553096206) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 117108257235091) (lf 7896125283639350624284) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 1130484879725854732) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369933) (lf 130852890460196) (lf 8389369933) (lf 8389369933)) (lf 114852675792889672121417788)) (node (node (lf 828746454143238280) (lf 9371864810638310735902) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 1130517868833275972) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 127556637229126) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 15772000427) (lf 1753174) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 7305658325498614562824) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590605) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 8707655911099364409352) (lf 128106595131529) (lf 128106595131529)) (lf 8855504637150434525356)) (node (node (lf 5167620109) (lf 9372080980121890029592) (lf 5167620109) (lf 5167620109)) (node (lf 131954281685164) (lf 9298023804341949300790) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327135043605) (lf 8707745986390446866446) (lf 64327135043605) (lf 64327135043605)) (lf 68727329169461)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416639157) (lf 1130512367516958732) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 101166210285606) (lf 14832804045) (lf 14832804045)) (lf 1139548161054703804)) (node (node (lf 1286299) (lf 139648580960286) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 1130537660042870852) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 13288603718) (lf 7986815079) (lf 7986815079)) (lf 3424565))) (node (node (node (lf 9463472261) (lf 7379400274593406222360) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 129751499767816) (lf 59928820162573) (lf 59928820162573)) (lf 1080995317913796782)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 117660629778496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 90169885884436) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664330421)) (node (node (lf 47830836387863) (lf 116558836432926) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 1130517865209397262) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 8707746005082144538672) (lf 17114587351) (lf 17114587351)) (lf 70927023841345)) (node (node (lf 999903581552459926) (lf 138550008840236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 15570526312) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 130857722298476) (lf 15503777959) (lf 15503777959)) (lf 3293509))) (node (node (node (lf 2617434119) (lf 94568200896536) (lf 2617434119) (lf 2617434119)) (node (lf 97318524510375) (lf 9298239971626505338924) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 82472767504396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 70926084186193)) (node (node (lf 106505) (lf 9297933718055750565916) (lf 106505) (lf 106505)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 778323) (lf 1062930884510711828) (lf 778323) (lf 778323)) (lf 16577781943)) (node (node (lf 118208171532423) (lf 7084360459103108497438) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 1130531059885998102) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 114361557975096) (lf 942187) (lf 942187)) (lf 3482023)) (node (node (lf 794689) (lf 138550545711156) (lf 794689) (lf 794689)) (node (lf 1026937276696404100) (lf 1130538762373087342) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1080992019110461640) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 8855247886883911794712) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688749) (lf 139649654702126) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 936825696897597452) (lf 132506252353741) (lf 132506252353741)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 1130512367248523272) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728667) (lf 10067378198) (lf 1728667) (lf 1728667)) (lf 1040507)) (node (node (lf 1677893641) (lf 7822284265248361283614) (lf 1677893641) (lf 1677893641)) (node (lf 8523358271) (lf 1130531061630828592) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 130855037943876) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 1324114369164140550) (lf 117661166649416) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 40136939708425) (lf 639585922467348488) (lf 40136939708425) (lf 40136939708425)) (lf 110016382146554406048989228) (lf 3162479)))) (node (node (node (node (lf 80273610948740) (lf 3539325) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416781) (lf 131956428636256) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 107761266884616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999)) (node (node (lf 112710479093899) (lf 6641539521041959993372) (lf 112710479093899) (lf 112710479093899)) (node (lf 7717953587) (lf 123157516910646) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726246480931749908) (lf 9076734911060837531662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13724936101521842143284)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703129) (lf 1130531059214909452) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 891803994274971686) (lf 14832738461) (lf 14832738461)) (lf 2089087)) (node (node (lf 1946329101) (lf 8855446048566051340318) (lf 1946329101) (lf 1946329101)) (node (lf 70922862534705) (lf 16845946950) (lf 70922862534705) (lf 70922862534705)) (node (lf 7986798663) (lf 127557308317776) (lf 7986798663) (lf 7986798663)) (lf 3211577))) (node (node (node (lf 10000375941) (lf 8855139800492854706200) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 9298023798844391161900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 9127854088) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1974385)) (node (node (lf 95668115988618) (lf 1277980) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702322573461) (lf 139650862661696) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 7674674278363839266836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 65428660084791)) (node (node (lf 84023517546404981246148614) (lf 139648580960286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 1130538755930636302) (lf 2056383) (lf 2056383)) (node (lf 8657838173) (lf 936845488106897456) (lf 8657838173) (lf 8657838173)) (lf 70926889525345)) (node (node (lf 253981) (lf 112161863598126) (lf 253981) (lf 253981)) (node (lf 46734412128261) (lf 16846274670) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621357445551800420) (lf 134156391448686) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440973))) (node (node (node (lf 10134560903) (lf 112160387203096) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221927) (lf 7822239238048180518958) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750395977) (lf 7674638245168773726220) (lf 53331750395977) (lf 53331750395977)) (lf 62129454063665)) (node (node (lf 663565) (lf 9297942725255005323292) (lf 663565) (lf 663565)) (node (lf 65424767508519) (lf 131955623329876) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 96767089967126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372058511608756486326)) (node (node (lf 7895918115861830975622) (lf 9297969747952281223198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559213) (lf 1130512369261789222) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 130854232637496) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 10773348927599370608644) (lf 117659958689846) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 47833655336967) (lf 6493884492663606050824) (lf 47833655336967) (lf 47833655336967)) (lf 15906726059) (lf 3490145))) (node (node (node (lf 109960357789828) (lf 9298023787849274884120) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477613) (lf 8855301945472603127860) (lf 4362477613) (lf 4362477613)) (node (lf 131955422757064) (lf 9396289548) (lf 131955422757064) (lf 131955422757064)) (lf 1085498367919390896)) (node (node (lf 29139004497941) (lf 9298023790048298139676) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 1130531058946473992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 101166076067876) (lf 1810525) (lf 1810525)) (lf 2056427)) (node (node (lf 84122774184073) (lf 9371810767442782191646) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228243487) (lf 96765613572123) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 8707908145663846449220) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 100067236438150) (lf 139651399532616) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729796874309) (lf 666607520231620616) (lf 57729796874309) (lf 57729796874309)) (lf 139104127639757) (lf 3457393)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 139654083887216) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181279307) (lf 891787501600555016) (lf 7181279307) (lf 7181279307)) (lf 140203907735787)) (node (node (lf 774704907278172292) (lf 7822131141761518780444) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 130851414065166) (lf 134705007206597) (lf 134705007206597)) (lf 139104664576181)) (node (node (lf 6641530511650192507012) (lf 8855446047466539712540) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 864792845495992472) (lf 85221547442188) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510338135) (lf 129753513033766) (lf 6510338135) (lf 6510338135)) (lf 115457101795695841518534718)) (node (node (lf 990878240020267148) (lf 95669054717996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389105) (lf 1130537660177088582) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577798375) (lf 13959692368) (lf 16577798375) (lf 16577798375)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 6641539518842936737816) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 130306155323589) (lf 1098953084459974664) (lf 130306155323589) (lf 130306155323589)) (lf 62129856946225)) (node (node (lf 3288457229) (lf 138548935098396) (lf 3288457229) (lf 3288457229)) (node (lf 134702591025301) (lf 9372081002112122585152) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 891794098670321684) (lf 135804116066455) (lf 135804116066455)) (lf 13798732086115580952630)) (node (node (lf 87421443301511) (lf 9297933719155262193694) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 1130511268542185492) (lf 1400987) (lf 1400987)) (node (lf 123709958095056) (lf 134152230699056) (lf 123709958095056) (lf 123709958095056)) (lf 14167680482238421270592)) (node (node (lf 794655) (lf 139649654702126) (lf 794655) (lf 794655)) (node (lf 11953940565911115702276) (lf 1269888) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621357445551784008) (lf 16509829238) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3424597))) (node (node (node (lf 11208351879) (lf 139648178307096) (lf 11208351879) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 8855301942174068244526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 792710508821479436) (lf 6510223437) (lf 6510223437)) (lf 132507192107217)) (node (node (lf 5436219401) (lf 98966515908636) (lf 5436219401) (lf 5436219401)) (node (lf 93696104703966975552176150) (lf 139654083887216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 108861718052886) (lf 2056413) (lf 2056413)) (lf 16443580601)) (node (node (lf 7896026205551422750854) (lf 7527091324072197799966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 1130533259983028262) (lf 12685058205) (lf 12685058205)) (node (lf 133056612319460) (lf 1071957874974769208) (lf 133056612319460) (lf 133056612319460)) (lf 3408159)) (node (node (lf 98967590576260) (lf 1572928) (lf 98967590576260) (lf 98967590576260)) (node (lf 126458200129735) (lf 8781280757807751200776) (lf 126458200129735) (lf 126458200129735)) (lf 1941613) (lf 3309923))) (node (node (node (lf 1006739467) (lf 131951596797976) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 131953475846196) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 8781325797102559870990) (lf 5839167571) (lf 5839167571)) (lf 16443662547)) (node (node (lf 83418980840614172431630340) (lf 7822320292945868685340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1130538755527983112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 114360215797796) (lf 6510321693) (lf 6510321693)) (lf 114852675792889672658419804)) (node (node (lf 828746454143238280) (lf 7896125284738862252062) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 1130534360702631992) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 8707800060372300988486) (lf 16443613413) (lf 16443613413)) (lf 3440941)) (node (node (lf 3154485291) (lf 131955086458956) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 82472499068936) (lf 114912455614661) (lf 114912455614661)) (lf 139104396091597) (lf 3228023)))) (node (node (node (node (lf 4630618117) (lf 5829873772398985314328) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511141) (lf 7527082324569524437036) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 9002947931467330224136) (lf 1679437) (lf 1679437)) (lf 140203907735727)) (node (node (lf 918828892453707908) (lf 9297870667660967264284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638579237) (lf 8855355995265201438784) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 1071934785230585870) (lf 990909030104334484) (lf 990909030104334484)) (lf 16443547861)) (node (node (lf 7822230220957683957892) (lf 100066161770526) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417835) (lf 1130500273023090702) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 11141120038) (lf 8523603999) (lf 8523603999)) (lf 1148555359906676926)) (node (node (lf 2080563215) (lf 112161729380396) (lf 2080563215) (lf 2080563215)) (node (lf 106115624304824) (lf 1130531063778312272) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 129757942218856) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 8264852997332330070040) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 9371864818334892130348) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 8781289767206029213708) (lf 130305886822541) (lf 130305886822541)) (lf 62129856716849)) (node (node (lf 5435940873) (lf 7379472334386467536924) (lf 5435940873) (lf 5435940873)) (node (lf 9002857885867424759956) (lf 9298239987019668127816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 129752305074196) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114783975)) (node (node (lf 118207768879239) (lf 95668115193886) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 1130500273559961622) (lf 1548349) (lf 1548349)) (node (lf 15101296848) (lf 8781713125362212110384) (lf 15101296848) (lf 15101296848)) (lf 3260675)) (node (node (lf 794653) (lf 1474612) (lf 794653) (lf 794653)) (node (lf 117111747289221) (lf 1130537662458789992) (lf 117111747289221) (lf 117111747289221)) (lf 16175145189) (lf 3539287))) (node (node (node (lf 13356032135) (lf 7084360455804573614104) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965257) (lf 108861046964236) (lf 7583965257) (lf 7583965257)) (lf 132507191877809)) (node (node (lf 10134659219) (lf 7084369465202851627036) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1130494775062216712) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 127553416003606) (lf 2056415) (lf 2056415)) (lf 135256306679992)) (node (node (lf 31337759301653) (lf 9371765731446508404766) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091037) (lf 1130511270421233712) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 8560226106682844512324) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 1026919682631049348) (lf 139650862661696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 78074452492296) (lf 126458200121478) (lf 126458200121478)) (lf 68727060930605) (lf 3260777))) (node (node (node (lf 13624270987) (lf 9298113859841822457880) (lf 13624270987) (lf 13624270987)) (node (lf 105564995961004) (lf 9372026952319524274228) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309215443) (lf 8781442890692871716878) (lf 16309215443) (lf 16309215443)) (lf 16309182643)) (node (node (lf 99516339626131) (lf 8855355975473992138780) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405154423445291032) (lf 1130494775330652172) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101305045) (lf 134151425392676) (lf 15101305045) (lf 15101305045)) (lf 114852565098911132447113276)) (node (node (lf 101165338640520) (lf 117658348077086) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819292319) (lf 16845930564) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 129755660517446) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 11745452171) (lf 1835104) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 91268592222216) (lf 114912455614601) (lf 114912455614601)) (lf 139104127590573) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p22487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c03e82028fab1ae42ab43f987f2171a3ccc7990ff51e9e40087d50a911d0e3a187a69d8f010473ac5911ce93b162e6860685c30b840f94ec380320ed2710c5cd0c4d05c60b88e208d6f080419e41938326047a359c6b70a8a1aca760c59105a6079a75fc59303cd38be2cd8e2e9d7b08e40f24ebb8f561dbc0f24eb9870e14ac0d34eb7844a086419e476f8f8a1dba758c7ab1d6216b275ac4dd08813ace00c83b29d5f3abc2d94eb18f8a1f82757c7a90fb1398e11d81e489830fec73144bf897e136c2604e0f80be383a756c47909793aae33a857d0aad3aa62c784ab07a51d2e74880430fc2019417ac7c50e950bce179832b05e93a9e013898e9d4b0b3c0f387ff0b693a8e003800302991fa6001814e8ea31fa43a842c580b20f6a160c2c5064a0b02750c4ff1d3f148429b4e0180be380274ec13b0a5212f274dc1070a16128274bce971d331ccc3968a189d2f28443938a1282ab009c0358009013505460aa800b02a138b63618e2c9d2b00c40eb4e9381be045a405c4690a79183627f85368c1318342a686088fe31b9427e80891c9e178c10a877990161fc43bc487390ee11644394e918b1216ca122c1f70489124e24984ec9d1f01e404b4e8d83623a2e0e189649d130df41764e8781be053a742c72910893a0e0e281b71079364e6c98d8f0c623642740c01d0422072a73fc0df0239392603c80ac931f01e404d4881838a21a233ec67d053521ae4358881036e2102435c1b1038a263a41fc5a503e920be72481b9105e06bc420443186ee10c2416c0ad03f601e411947fd89fe14041e4453f9c8e20b229ec53f09a214f23cbc3210f3e1e5a16ac2d5102e1e263fe8788905b21ac41681af107d21ae0d881b9113520e673f886b038e06dc41c486b9cfe20fc0da886a9cff06c40e281c312d1066e0c3819a9c87390c412c1c7038a06fc4124e7d8a4a14da40fce7d038606d40de881e9cfb39f441281af107139f60d881b9112139ee03c809888f711ec3404e7980f202aa73bc1fb001d39d616781e69ce70ddc1cd4e718b260f42737c04b07a51fce3f487f29cdb0a4419e47f98b42155a3c1c7f90f0539ae2d88e6983ca1ffe31487d88f031ffc3c04e67801600340554e6590121ede3fe87b69cc700b41e34e618aae1bb433d84ec915722ac0df89e8922f245c0d7898e9cbf13d437b47a98ffe1ea272ec2cf13911be637286f89cb7031c06a80d3189d32860b3816102da328237bc6e50ded19de37686769cb3157c1f783b28cef19dc27640218542158401081cc9caf011c16681e51cab0bfc3b487ff0f19394e06f81189ca3069c1c383830161027e29583870e3d027604e8005013d1f4e1bf87d29c9f0d2c2f186fc834f06240d3470b8dd60dec291871d0b3a0d4c281870b1c9b173409044c58a46392a218c1f904ee0972216c42d098a10c26e5c4fd0bba372a725c6eb06f61c7a724c82f03622272723c1c51c8b06fc0db881e9c87390c41681bd10d5390e0dc81c311d53906286870a82431ba4384870b0cea15dc2ab411b8236001c0904e3f80560e962bf83a3856a0772039c3a506460e8a038c073000601c239ec03707851cee000873d0e75381e02e8e069c7b1bac35c871d09b61a0271dcdc50f8d37b613b8dec9c0f12dc7034e398ae60f0271bc5750b8d38d631e85850b6938ce2b081ca9c63169c0f84e2f85be07ca716c3810e35125e32f80b08923124424b84ec9c57166c0f84e298d461b7a713c59907b9389614882ee9c4700dc08e478f8ec21e3a710c0df02a51c8637587208f231fa43c84e1f88f213b221ec579087a0f023fac3f91c291f9e3ff87e68e871d0c3fa4e1d8ec21f6a70dc58100720f1270cc7c50f4d1d8640087609c2f0ff470ac59907b50636070833c810306340404e139bea0ed2708c59f0b4e0962707c5a707b538362d281f29c17037c0a64e0988c614da6ddc5051b7504461ad819882030444080800e821703f4085800e8333142c0cc4e078b460f7a6fec1871bf938161a883a09bf7061c6fd474f8fd21d3a3f2c7f90fc920763fc881c9c071ba438547a390021e8a700c5a703e537fe3e387b990261ee23bac8070ee91ef640287c88e8b1d143de4df3830e37ca6fec50f1bf70d440cd4df98f4e1f143b34df7869e37926dec50f1b7937ce2888df28e371bac38d4df58f4620043ed4df386be066a3f5c7eb0ca11e1e3c387fd101137c60fc82589023154c2aa86248fdf152c2a686248fd7204440987ea8e8f1d1c3f74def9b8a200a6f6c34f073537ae1878dc09bd30bdc6f3c33104c137960fc82309bc70c9c1304dd7809a01bc00280aa8f370d8c6eb43958f360e520d4c0a703511e1640387849bc311dc2574dc99b92194a6efc2911bbb07e41aa833c8f3720143cd4ddb86ae04146dc4dd98336065c1ab811c9baf0a2c16a481b821a06023e9c1890272069a3cec57d078d18ae3af86298ffe1da2058c6290aa218aa057c0af001202c23a4c81b072a1d243ce47398e721f4c2a44dd5827a05fa3bfc7f10efd374e12287eb0efb204c3be4dd181be003a6e7c1890351373623c84a09b97194437e8dc98fda201640388048eab204c3aa4dc790321d763e8875c9b8b204c4084dc3864a0bba6e0c34d073536fe1aa822c9b7b061c04a8dbb86b6066a0ccc187020e06626dcc18703310cde2ea833709d9) (ReplayFast.packedGroup 6 0xd40eb4fbf8a0a37ea666c50503352ff602e83d897eb0dd4184839e97e333345fa804b00922fc25facccd17fa011c5fa4ccd807e01040218ccc9f7b15d4713c02b03b510062008e269f7715ac151878e9ae315c42b98d709ba301546e84fb98b2607927dbc0e1053507d602b81f49f6b148c38e4e5580b23bfa2b4c4870ad11e663cc82cd1ca91d3e02b874e9f67162c2d94fb18f261dcc10a4ed58aa63b527d7c65b0b8d3eb601881da9f5716542e343f98ae60fe27d1c5811f453e7e01a8f9e9f5314a46e746798cf20a6a0c9c02f03253dce2c080391ee50ae601a857f057207727d3c0330785174e2c080390791080e2e9820280cb00640324fa58b0a16ca7d1c039078d3e861208f149e3f15cc2018e629e1b00dc78f4e6380663c322c6c58d1cc53e7e2ba82b303b91fd602f87f48ad70a8c2b54f9d80ba38527cdc56d07653e3e2cc8f8e8ad715ac0e64f998cce100c2e34f97883217527cac5990b8d3e4e14882f08f1f1e3c17f4f918cce0a1a7c7c3fd05893836706806c9f1b008c15081cc9d93011c7644eaf87ca01247574f8b8afe07727c4c4d109793e1e2a583da9bcb0d546f24f85821a37327c1c13501d53dd601580511ee93e062ba81da9eff136c29b4f7d809e01aa7bdc16f00d53de6027806e9eef0a84010878f06013dd62cd85751ee707cc0f881dd1bbe076a7b8c58103b93dbe19682309edb102433385c69ed700b4202806e9ed316040ed4f678442076a7b2c04f02e601aa7b1c053080201ba3b8c0530ee13d86016840700dd3d7e17c82f3059a273a7aec04d00d53d6e08283570a1e36e2225c2510159111622284d508953aee2c9804b04763aea3d5c593009618a43d54f298bf619b2773c55f1dce25c20fac2550b4207d23a7c2550e9d332e7948cca9e2f3c5c4b84f4d8d22155a2e7c3090735087610e85cf1e993d6614882ba9eaf16940f84f558402155a7a9c34d057915066fa85409ea31f6c2d64f4f89360f227a6c07b04053d2e6fa85ac9e930de41d04f478d4612727a2c4231cb13d0e28187049e83156c32185ac9e7f0b740a94eed808e3bb279ec4ff093d3cee27f84ec9e731f643d48e709d5f16241e8855f1d5d3cde1c3852b1b9d3c462af85b2951715742d94971803e3c422b4c569076925564aa8971024a2a2a4aac129024e255279ac37f03553cce19182f69e6300b4797c5730789078e31481e29e5b0d446dc4f2b86f2068a794c4ab1a012986530812d14993c9e028806e9e4b0a5c0754f238a1e065a2dbc4dd0a6d16d60288dca8a8316dc2a085b49e4314940d24f1f89361e7278ec05307b1389e0298e269e3714ac0d54f19883602026f4c37d1bd13c5e6fa8f129c273c4c2af80231c253af60228ebc9e2b162c0f24f138abe16c23b7c76f1d01370e6e1839c9e23109472c46758dc619d43704ebb9d7639c277bc55d0b6d3b962bc83c49dbb0dfc752c5251b9d39d628281969c9f140429d4dd989b612826e5c24f0e9f16840f840018e9e0002409c5a707b9201e2c58ea48e970fb43a548018dca372a3f8c1871bb11f5e2c58ef68fa3156c77247cf8b1639a23e2c58b1ce91f0e0208edc8f830d2c3f843378dde0cda3cfc59510011e6602587988e171b9472746ff8e1613120c8c6e50dfd060e0c181908f370bec3cd41a1830a06820d4c38303511c5e37387168e271b9c38946fb8dca1bea37ec6e50df91c5637387148f171e7c3c547538f3e1d4a3d8c7d10f9d1eb63e887b08e831f143a0473f900e1cfa190c80706411e5640387ac899f204c26745498fae1522267c7c1099d1cfe3e184ce86431e5419040018e7e00023a0c74100013c3e2aa86049d9f061c7674ebf8b3e0f5a740c04b1d7d11ee376847a8acf159c7404e71809639c2720c6e91c8137b61bb8dec9b77061c6dd40eb831603aa340c6ed0d011c6637587188e3b1bac38e471f8dd61c7a0cac1870329065e0c38196833b061c0ce45d58dde1752384c6e90e111c1e37487068e0b1ba438241a5831206920d5c1890355068e0c481a28e1b1ba438647b580b61ed2771c5a31dc538be02d8e2e813f1bac04f4f0d88720f12785c47909713bc6098800e846b19d436741e78b163bc40f3422f845e0c9c11a4f098d921b7a783c05307bd3c1631885ac9e07003404b4f0180a63bfe2cf83da9dfb173430142b18af20ac26efc37d1bbd3bee26984b89df316840f94e699c6a08ec7344ef7847618f47354ef582a600340564ef38b3a17342ab4e759cea3bc63ff85b29ddf01ac706c00501591ed61758e0c8cef201c3da40e78cee13b407384828933038c27644938932124a776c58b1d91086e2e7821a907f016c175883e9dd70b7c7004ebd8b163af2774c55f0b0a18f42d842e18b4a0b82773cdf51d213b9632285b08ff712d43fd4ee380ba12dc1ee4ee18b323b7e02983da900319742e347e390021f8a346c569090e1a3276ec2cf1caa39d23c9c8130f260c8276dc59907ad3b661bd83a09daf092c19e4ed58aaa189a3ccc2cd1d7d1dc62cc840107b51ad635a87990ee13b4e36482f2894f00a403544a38946134c2534ed18d9212fa767c50b032d3b362a686268f030cc412b47698f021da2764c2cd03cd0ac60198ec885570ac4155833c9d9717242f3412f81ba04ba3d5c1e5046e02b23b7c76f0f553b2621f83c48ff712c4276421b8492)) (q (ReplayFast.packedGroup 6 0xe1c86a81a71b9e1b0402a8ef4a1f700340a950f9887611c2783c4151e0e102a87bc05103dd18ae31581c88e4314ac1c387208227044c0ce50f58c46155a080c50b020143ce0fe85d49ecf00c47b34fdd86ae3f726e4c5dd08b2372481ac5dd206943c608684a2a1df155c3d3d0ed03da0bba342c6850f4d43b635e86c70aad43ae1ab8db8a1d30d5413c81d303f208b230cc6190c3a155a3f5c72b0fd5425e2048f26a103162c84b4ee787d23b9a38ac3710e29378628b8de09e0b161478243d18aba4202021c04307a1439e1a99006a0070d748014f998ae63e627d0c0411f413cfe0728f3ea1b7147c86d4fcf86da3f3a868c35921a13e6e0128f9a9f73012c7dc4d718ade35c27f4c4fb1fd143961a9903887f316641fc4569804615a2813c34b204d3f762858fdc9d53140c80a404980923aa2871c3791d4906a60c481a8a1970d440cc42af855e432a7a7c57d1e9d3da601c8f68a09f0d4c8274f31880e3cc2409c05f10253bce1bd8e4b1de61c72870c37920dd437e29285388563386c158822aa1bb066c83c809a820336e40cd80790201436e1b987129f9f146c7e743818a460e0438e50d98a02119c29a50d78d461282809c35b20252c2e30f809e80372c3458584ec800301dc00d80008fd70d9c308826b0fd5435629583870e39405e26884db0d46405a869c13906fe0bb2868c69d0e0d433e1a98379200d3fde12c825d00f23fda7f1c3551fc60af2300c6011c813c6e1c2861f0e351f5635f87d4863b0e1c295809f0e3a186c3ea42d9870e3c6a16bc2d9063a0b5a866c0170ac21d2a865c0e10cf13c560208f149e9f00dc7a74f058ab63c12864c4071dc1431e02780df02de054a7b9c0510b4a3dca862c7111409430e00183daa18318943608786a17f10dc30150bd8ada009485e41cb804a15b40e54a4d85a6293283dc5990ade41ea85ec3b31bf2072a7c6c56d1f1942ee02087d6a17310544f14e698b16010473450b7883e42d62af83b2a1670fdc858c4371c3542be01890ae8e8700e4856468d8e861a32857c57b0452076a530c24114c224fa856c223069142ae033800ea15308e40cf891ca14f0b347dd50a58cce11ba851c3f313c50f461f383d0a143009c037509f87d2278a84ec251015d3c5e1f78f1687470e8c0ee909b8566128284cc18f115d425e2ad85b09c63017c718508380be169c84142e185c212f284ac2ed01ef0b344d44001800203da841ceeb2105424e36484b8a12300a40bd508f847226c2846c6910d01422e348870883cb18ac0f250898b2a1892843c18f1151421601b8e92a1070b8425e83dea103161c2d94abb8e222aea83fc3e313c541f62cd85c6a0f719842e34a338c6216ba0ecc57f03b122fe45f8087146504be01f815d025d38ce71987610fb616ba6afc1c71abd076615a81d8a0cf0d7c28890671c061a4435250799be600bc82950778286051c007507583fe0972352c5f30bd6155a34bc6970d4a155a0a4c37f0a5205240d3507386fe04e40d150718a5204ec0d2506f8a5204ec0d34d7589c6137425e4d5f837e06dc4484c1b9abe306c1f38d74a0db142c34d9066a0a71444829506b820a0b02834c51120cf0d7c38450658aee1814831c5550d5140962889024a0ab144482a5061870a097e36085270e39096e12f832d04b53b3e0838ecea06f0d5c81b470b89e63fb4385505f8c3e416255ed0151579417609f817ea0b7148c82cc3850e3d415e2828ddaa0ab0414829c35f1b7141461af8df308763902827c5031c0541361bb8258a097055c0bf47c183ee09943e0504980e6411e1bb8280a08b00a4037504386a62fd2820c377207f0c54815503d86a6380a38bc51f06e61ac438b503b8a0a405280fc34d061e0e7a404d01f101140e61bd839ea06f04140ca475388aa1faa1a4c57b03b5022e1a4808b0d0e1d4c4079026a06b13f437e467b8cf6120a6e3c34d073d1c5e09687171b8e0682819c311073d40c602d81eea05f13fc0c1502d885e1324299502b86a20e7a814c37704f60e82813c5e309fa0642812c35f1c05408e27e870aa0430d7c0cc42a78d0e0a9a762c5771d89407e3db848c9d1307ac74445ed8bea17b42ab501d86ce1c4a2e7c3750b9d3fa61a386870df51fb63f5865109923fa43f6501b869e400c7f94ed984fa3b62808c35d20211c563088714a03313742235017821a1282809c505202540562918538a02736ec6dc802f011a03e400742a7868e0a9c37d50118a063fba807c57d07894036291853688fb11f4075500ba00208aa804c37b069e401e18a839ea00b0dec1a783a1200737cc28882271c0540062bd81dc9fa70d3c13b8fd29fff11e425d4ffd84fa3fca7fdc50303053fe608682be9fef015c0074ff58c221faa7e1c54f1f853fce18a80729fe311bc29e4fef8bf2380a7f6c80d0f6214ca7f5c2b3006a0772705c05d1c151fae3f587149fd31e54217439b86ea0c2c1cd4fe78a4a1f4a7f2c37506160e7a3c3c5a307ad0a9e3c382a69fc70cc41164fe188f212727efc32d04593f760898db89fb7178c48c4fd9862201ca7ebc69d0e113f5634d87089fa70ddc1d04fd18a0a3cb27e7c6b10e25060e290853881170d1427c808b01ea060a7e6c4ff0a713f2e3f78faa9f93168c76f4fc7845607f43014ee5806e3b927e2c18f19653f0e2aa86029b830dd41818dc09f83) (q (ReplayFast.packedGroup 6 0xf1a3dec7bd0df544366688d5305a6341a72dc4f709e613c447d4bd1837e06dc444469786b21a5c3864bcf97a2396c06780d9179d03fe1ab910d01fe0afa901c08711153e0e2bd8e2685270a4c7c1520189ea13dc2798900a3ff071c8fec1bf115144061aa9100922313d427b84f1122147ee6b98d8f07da30628fcc579078143f62bc90fca3ef014c8fac02b00dd47ce0448085112547c6015910a91bf06fc46f51ef88ae23928f6c26f123547a64cb91e8a3d713d42798aa0a3d326ac132899aa3cf08f411c8d189a6b090469a491d924209a448e51e598a2084467551e3838e47860db8920959713d427984f1159520e629688389957333c602815d1955265e1378269132d43ee00490fa885f07dc21751df8016000c08f518f8a3a04b40d046938d26463a3cbc5090f2d03960c480e503553b168348ec5204905c60b88f48a06b1c546f79034a0c715dc83186029b933a547e0819486870d0c6e451dd86a240e2072c0e5067904861af812098070244081819485c70e1c89a825f02a5039617380e482e343541a89151070e14ac0d382e322923cdc04f81870dd6039419e807d1d6e065412f817097a3396c5e880cd180532ee1508cba8b9b01342e680aaa2b300148ac51db800a000c05551d9a32245028ebc02b00d517fe2ff86990e0d0396072867ca393414c07c91c920e5472e5548981836a2602475c50f0206472a44dc8eb037a06d444d48eb91d606bc4b447498e923f3a8eac6a31ff1474e09682d4a3a3009c0bb409586b6025277cce791df1411e8018f488df30d3c7f2429fa08e0e7a103c345040e0a8c14f86f8a39f434c1269072a39b0d4c1cd4fd586a63f528e5c093032d472683c9110a38f04e40bd4227844e0a0a83acdf320f243744c79074a38b00cc4c751c38d7611fc25c4e618b46398220dc4dd083547063ab91bf83ee0d141904f4986a23d220c8c34703211dd682990790239084e0fb834b0dca1dd4190829f042546f636486dc8c030d74300508b86ba422a8ddc57b0c0546e633c91b7801a002c05651b5805e045a8d9c29905dd08d637082350dc546c624f84a10d3e0f128d7c00d000e02628d6c00d013146ae1a39034a35345542f351a78d921b827eac5091fa9125624a811aa34b009c04c51a38bee1c127a6c50d1e99468604f82511e6d3d362fe8f038d321c12720c50d1c821c242f785fd1e99203e2cc85568f2f1a6c3824253805e3c0c0c9407d84a601f216ac36d0d620b547e746f98f2e203c37c41f1a0e604e40f890d2a33f15d40ee447b85321a4c23d519d8d3e1b8a8cdc1310535466601c8f70a32f09ec7395195809a02b28c9c2af06794646003800b00d5463e34f8556a31b08c4116918b80623e2a347c3370aad1a2e1ac90328a871a3c2a1868aa1eb188487a45a18b4218928c4c003023132366468c650166306202bc25d04b2015c73c51878012000c04d518586b21a9c284870ca307009c79351819e6e0e0c1d08251013d45fe1ab917aa2fb373c7538180a2f704147d69036a2f307fc0478f18a2ef15d42b882c08ef3177c3bc51758af61812877c2910d421a5487746b78dde1ada8b9c5510c0945c6017803105813be612e8ef904ad45be286916d86b23f5a70fc5071c3d45ae1c39116a2b3000c05645cd800a01aa101d15920d101f603e82028243144481281210b9a027a7d6d1691f5a0aea8b4c2bb0afe0afa3bcc34b042a1de40c8516781da414a3bdc4fd0bba0642266c2bd0af6443a217c2151f621dec26687ad085d459602a814ca2c70dec80f51618b8a1b8a8afc3791b9d4576283844083e307c417842c985921e4a8adc4e509ae127a8acc2b720a51fb622c826d06e218443f65157966244e60139138a2ab1f943ee5153809a014412b4e89827a3a22090d0d5013e16740904fdf9fbe0e728a8c379073d051e29481470355453e26e808d010145362dc86e0852b11fc35d86950529304e1f28c12a2970a441765149834e01546e7410f86aa043c0488194a28f39240d14b31804e01aa58bc02700d92be65988af901662c5a0f8c5a503e102a6026806b000a02a28a2c04d1c913df67518f7c9ddf013477751439aaa339c0b28c2ea283013c0a942d78f120b5a89fc027045544f602881f2a27734d469886311a6544e60048098a26f0f842d951358d864352874c51b0e2937761c18ddc8beb17d487441138a16044a899c69d20d144c62fc90d0a25f04ec0bd512d8d460434160512b8b2a155a18ec09f0c2e0c72894c5f71c81449e26984baa24b013402a8178885b0ea4216501989a24062891c32b057507c602b81f0a2431bbc0fe833c9de30d540e986a1057904de09b8ef0a217013403742138bbe07dc1094095812a442a88fc13108f93de60c0831f9ef205ea16dc18b05263772121c243063e0b6a888c0a7222107460e88109058144766898cdd059a352288dd117206d44662328f28a22f373c03c90fea22b14ac3e9511380fa43fa07fc0ff021e003a251cf690945106e20d90fe9d9b152c7664ef5a1aa1b0c77a43bb87763c1a888c0a5001d0a5614a86808d1b1a342b4510f857a0afc01a81daa21b0a4c00746db8d421b6a885c50f033944166dc9105033544267aa833ca20f00c47c05105805e026a881c19b1b7200bc4c75101867a07f42ab50ff834e373c02a80aca1fb00cc1e44ef58a56) (ReplayFast.packedGroup 6 0x940388285050e056411b85ff03f23eec1808fb9058e44f468f82cb04a71cd44e38253142115163c985b5050a33a411b8fb88a8715ac2a385e90a8615122f4cd550c9234822a3cdb50c9234da2a1c2a30c5634ec37985430d120ea42a385e9040a0844628846b00e2409483589c68c570a8c012864900e205647dd8301058e09ac89e8fb91a3d15ae67d8dad1a9a36a469982a3071e0c04164c15900e1072e2cb86d10daa15642a685c30aea16fc2b785730412214c12782c9039633ec6a68da9004a15aa0e5c1cb0a8b33ac3248d02839700940e5820d1a4215ac69b42c98b2e1b4436a85590a9a170c2ba85bf0ade15cc1048853049e0a1c10285ff039633bc6818cfb19fe1bcc1c889dc849f350c6b68cf11aca35a431986490546359c69290c11ab60a14143824f040a18aa0e6ca0910a615cc2b785bf0aea170c2a686d50da2165c5d881cd181e35b46788d651ad218cc32480171ace34942b590c10ebe356c3148627049f08dc1278fb91a1107362cb86d50a9a170c2df856f0ae6214c5048bb10aea156436882c9039a34142a283f10c8e30ba2a2cd97183233dc76886f305460f9c2b58d730ebe1d9477186290fe6336c34481650a8a3eec76482c71c023442164ccfb184e36a400b83e71afe3b8c67081651f760b1c1668e011a2d07362cb86d50a9a170c2df856f0ae6214c5048bb1041215d42ac86d1059248dc6158bfb185e0a8c0128649039a32bc60242c98b2e1b542a685c30b7e15bc2b9885314122ec410485750ab21b441f380190592361c6798d83157a1924151856b1a5232be3b187650fca1fcc2a186890752151c2f482051f210b2600c83e71dc643043c98caf0c660b246da8fbb058e211a657cce31b5e05947dd82c7059a380468c4bb19a9a350c6aa8c0b0c660f9c6a790c11a892af66bf86f31b050a961528cae84a7170c038856f0aea1b5436882c106aa41ac084816f046601bc1299138941f170c77041cf804a073a504c5c313c52716280818290a716fc50048479b0e3b8c7008ce7059a347a129c6d50da215d490b85c30a9e165c28090150306094c8a586ce84a71ed4129817e8f2733ec681863319f91d9e0df889c8deb4544039834f0501172e2908ffe89c7477c822446ba43e428222dc34d242e0e721dbccf71b3a0a8c6a442cb9a3e1bcc68d4253a1223c9a104c5730ade16fc2ba85c30a9a153c36a86d10b2e48c422d841f041214041db825300e211ac1658723157a48e491b83e709c6177c6bf818307ad138e031884688eb002c8c442cb80e20b2a235c07108d60b2e23a923684a714047f98281245e48d40c1853906ee0b2c26e903f0892487c12990a1030111ae03892391b5a340c2ef90bd2476211a1dbc45b0a020d3c1db846b073d11d642989ea88e70d3c7ef446b86ea48ca1dbc34f06f613141ce82770c4d0b2e80a8fe50d9d082636886d50b8615d42df856f0ae648c422d8559059608221d5c1bf11610b2e20f923907560b2c1db846a875749046da42cba4721a1c1d58d551a06107c1c58025039a1d943b387911c323e6c165830087571c8c3979242859705641648071246d0b261f381651b0e3b8c67342098da21b542e185750b7e15bc2b9923108b6283c2398a09041236d4343923d13890826368856f0ae648c42df86d50b8615d422d89eb24720eac20f86ab0e4a285c1bd86c30d82274c50682090d0e371c4e2420988ee145c27a86e50ade15d42ac8da9176233fc6a886f508ea1d8c3f282cb091a1ecc26782c90b9608242f342cb81da0a848bb89c485931ee46f082cb059111d623b8f8d039a072c246828b04121ecc3dc879305963782239c507093a138c239915c876f1bcc67d83b71a9911ae6818db51aaa0ede012856b1bf20eda22dcff1248a27ac22d8a0f089e48fc4f58a0f089e11ac37984751b2911ae2358d90a48b116c2ee8dad1b5233ec6a687230e5e0a8c921ca1313860dec6e352418e5e27fa22dc9f713c227d422d872f247f11d46cb523d869a485c1cf523b80c648da91ccd691ada1bcc6b2485380c6214a91bcc27185e1bcc6155235a42e407a7f0c4ff1fc148be27f922e934f17844d3523383061b3a918c56f0da248b4501522f893a136c29c522d86a61c1a6e6c4ff1b9948ae18a91609ff30a441828ff8a4530e0c2958f37244f069c0989110a44b17dc3cb51e786a644a238dc3850e3517be2f78f9690133fa43438808a31f0dcc0d045ff86ba17fa1b5c36b231d44b61a89150a23f03f488f4f5f89fe437a768c01719ed292e0918f5e86db0db45254d35981e0fbc6124d059b2a35a41f88c2a98f3341463c8c97047631f2682d1e71a6a3412743c34b0df5323e0a08ed08947043435184a317c9254e4a98fcf12dd2f96189912c852703ec14940d58afa0f22061c0d501862f92610cc210176323a02dc05b1d0d488e1c4833ca44301741ee521f8012000c04b521d8b4e155a90dc033078943f621f90fca41f1ed425c520da41a303c9078c24a43301740d2521786560c8c15e5215801a001c04d40e381c60462909c5110e1939ce1a68e7282270d5c089521187e63572906d20d1ac60f9c6be520f87ca3052906c3ed07e6356a905c4f309e22a6a8f6d1ed124145c62bd860a890345c44c7429389020a4a904c5111be601e486e52078ae215d415e4821838a06fc41052058ae6)))) (q (q (ReplayFast.packedGroup 6 0x48722f2c7e30d0a179244dc6ef0dd245d43018229083e2b6c00f90b490a71bbc3748b69217e2d8a425c64f0c762daa423c3e50ad1203e37786e90c5e193c3228ae9217e2bc22c6cb631d7a16345d18b8b1caa2c9a3fac55b0aba2f145d290b3172d17a637786eb0bd116ce2c5804116be00642af87f316da16cc2af87db0fc21e8c17a8ec30ad201942428b3502b200d4159811d01be058459f47f38abe1bb437482b50afe1aa424283b51bea3eca3e8c6ef06720cbc375859f1caa095c31647ab8dde1bb44074031806208844c747638cca1d8a3c9c6ef09d20cec26f84d7171239845bd478f82d62cea3c6c55b0e950056009801515f91da621483b28ecb2d445a68b4f21662d5a3b1c6ef0dd2088c8ba406587e60192347c55b14651a265d483ed15d919be5768b8f07ce2dfa323cd5f113518ae5c783e516fd17a62cf862c8ad705bc73f45638dde1bb42c08556896b1bbc37684b50aae160c2cf8f111c6a2e122a2cbc31dd22e0a25ac57b0afe12d42c58b5716b6191477b44b58fa22a2c5e242559f46118c2e9420d86a61c220fac4670cb607d404e8c6883eb12d4233809d17a6119c04e82550cae11a43178f0103ea15140268f6b0ac608346268c5d0abe15aa106c55b013a158c2b5820d23e231222b5c09d0b1616c43ec8c5f009a1eac002910a8ac701347b5855998be0f9462d454588ce027412a80c1187508361068c4c808b011411c825283eb11a47808467013a09540fa854513c508361068a348a8b01442a283e51ed6316a2a3c20d189515160608c388a8701448fa42558cbe31420fac05103ea09540578fe71c1912d6233809d0cbe034c62844b18afa3732239c119203e047a22dc72d20390f761889196876f157c1f28e9085ff0d440ca42cb85663a52129c58b1cd5093e1a7827d0741078e2cb85c683930d642818fd681ef0dec38e40c58a4a0de40d340b9a3c6472a01fc2b52315005e25a87868003094c0008017006e00b436886d500720b040198003004a165c1f085c7007e3e64330822f1a06031461b8c3318120a8c1068998807f00ec1f0803f07963b8c1ee817d0d92211c425403f985e361c1f58d96807730bc0b58cc4802f0004001859707c2005c1ed80b91b0d005e0008017004e00942cb83e10b8e199c330802b045e1b4436a80290582094c6818d3b00760a841518cc8807726641068dac802f165c1f08001000600ec1ed8d86800300942cb83e10b8e000400b803f0cce072407b8d871f1e326c05e8d3a81ef00942cb85c70cb6199c1298c171f1e30d46048be7047a3b8c5fc87871c1e1b24600825b01ed00fe6178d6d07e2365a00bc5970da20094129800103920f842e383c7078a141c6178db51b0e1fd47718d1f19ce059416681e3007e113412782cb0496340c00b8fba859734ec3378e55017a326a0f1c437087e365c0658c6e807f0edc01283c7078a141c2cb85c704a61b54368803f1e3e196c21981e31a56032463141e3804a165c3c386bb096212d4347403f8b2e171c6bd82cb1a5e19bc77187f51caa337488e8d1305fe324401f878d0472078a1dbc025078e0f1428385970b8e094c36a86d11f32198c6bd8d9d049e3b8c3fa824b223a3b447dd8cf6839300ec61783eb1b2e3c7c7cc80c598de032469d403b985e0f9c6b64001804a165c1f085c70c5e094c36a86d1000200ec05c86610cb63db469d8db3071a34ec6d68db50392340c062820d054611cc22d899883932edc5dc8fbd1eea081468f804b047616343b48274818b340c10682a313363f8c4dc40b99ada0f8c6cb403b9b0e165c1f08ede80030f8405c80c5004a0f1c7b18f271ec201c48858d0f191600ec0278cd904a60b3463180250da205646c6800103ba0edc00e8fba80030564242829d021a32dc06e8000818b02e41f08f1f03920edc12585431ec6442c64580c51af507261f080b9004a0f1421f82530da215141028f631e4e3d840388d0f1b1a362402781590ac60a8c66c81c9059a1e3a2a2c3e1017200941e382530da23d8c0388d8d09460a8c4df4543a19234aa1dbd0c919e902e61f080b9004a0f1c12986d11b6a0edc68182a300e22f944df43b7976e2ee47b9919f0496347c14e8d3b1ec201c48858593009e056464d8ce70472395a05cc3e10b2e31bc8858c9b016e02e469d8f991b2d0b2e14e81dd076d094e36a8d5480db0134036424f804a165c223878708321aec2ab424b84423da2104c221220d072e2c98e6e804b073450780250da21b542e185750b7e15bc1048853039a35fc6a28d8719e6360c31986490de60a8c6c08d2903961d940388285050e1e440ac824b0bfe094c18040258b2e1b4436a85590a9a170c2ba85bf0ade15cc1048853039a093c50481cb0ebe1d8c3b286290fca1e443f985430a8a00941658d4d1b5201c41428159046e3eec7dc82c7227a345a165c5970da21b542ac85c30aea15bc2b9820910a628240e6854d0b7e093c0e5875f0c521d8c3f287650f221fcc2a182cb1aaa18cc6a782850b6a08dc7dc8d068597165c36886d50ab2170c2ba856f0ae608244298a09039a15342df824f03961d7c31487630fca1d943c887f30a860a1416582371b6a3ee43198d1b0b6a36ba165c5750b7e15bc1048853039a28242cb86d10daa15642a685c30ae6093c0e5875f0c521d8c3f287650f221fcc2a185450546) (q (ReplayFast.packedGroup 6 0x3d9c1f18b9f0846102c4f043e38aca16242d887db0f463d141c78b0885bf010c5ce804308820b7c2bf87990dde1bb43748bad17520f8c301479989d2137c26b84e51dce006e5d690af00350b7e0f380ed22b6010c1e5819f05be16ac20589e5090e2eca16fc1e701da456c02184410796067c16f8799090e279420588470dde1bb437490af0af62c3c2ab85bb0c050b7e076832909ae020c212819d13e622b424380f501e22efc4de884f06260b7a1dbc7a30fb60eda48ec5890c863c4a3cccbc5215e2c52207c04308820f2c0cf86e91ece08842ba840f13da27842f1899c83cf079c3b4415583ae0554082809c8ed3010c5ce438f803e1da20f3cb3b006a0ca419781e7084610943cc8f9f108e42bc8568b0316020e7458c838f13ad211e2ba819f0dde1bb45888f6716d2155c2cd859516ae3aec5e147998b1a193602183cb08150b7e5bc86ef0dda0cbc19a85750aae166c2cb82ef16b62f2c16789ca83cf010c220819f13c20f2c37786ed081615d411e40498afe0ae415a915b0d51010e0cf804905be19343cc8b7f16e62ed42ae858915161f6c3ec87a30c521ea4423804316762bb40f38b530f6a3abc5a241e780963bb40f381cb168a0b1c25490c68f873a5c4ec464d8eca2ea43e182df123a1f6c3d1864c8087162402147c58f521bbc37685570b4a39c45a6464d833e0ca419786e90dd62dfc5b98bb30afe0ae459d802317720ecc3478b65073a19341c789db0f8a277a347c4e909be135c27287630d1d24760cf8e9085bf01243b283cb17522ed42c482df0da62ecc27284d7093a2dfc5d4855f033e2ee44f38b3b0ad21e8c3ed85ad0c82193448e49e79752067c3748feb0af62eb432086f3157e168420842df8da62ecc5bf8ba9033e279c16f8b3b033e135c37484e505720acc24e8bb3137727b44f2868713750b7e317855f05bd279e3178b7f1752157c0cf84d709ca104471f849d1766168416f8b3a8b4300ac15981750ad7464408e40498eca0f2c2d0862f146a01245d4856b0821163e0cf85ac85bf3d2c2b440498b4218bc2c78765033e2ea45bf855f05be2d14758804885bf2dfc2d0862f0eca2ea451a819f09be0f2c35584e50972163c3758f1313de279c3ec86b10c523a044e482df16a51a3e5d68f670d1d28d63b286ab0dc127664ef89d914231c944ee47c593aa2774234872513b116862d0858c8f3f0bbc72e468d8c521f641db45a18f3e1d941e5819f0dd62ea45bf8baf082200ac2d08e3f176619cc3f78feb03ba2cec14e868c8b43157c0cf86ef0dd62dcc3e285a116a51f1602587c48ad700ac5bf855f0b1e067c26b84e51c7e12745d985ad0fb61f643d187a9108e012459d8b45056615aa507cb550d560cbc19a8b7505de0b3c4e9491d96ca214e3b18bac8feb2bc43b18ae08f87157c5bf479f87961d943cc86ab033e1bac5dc87110c722b0420886d91c7e1b823ccc76517511d2e0b6874a8ecb130c2c6468f8852006a344c2590cdf27bc4f58611135918ae37786ed0aad16360cf89e2898715d437786ed04790f8e2dc8556847b16f42ab419f847a130c2b185970b36466414e83e11f46067c1f18f9f176a2bb45b98b5302da1f0a261c19f0b1a19ba221c5951f5d110627484d7088642bc22043e389ae139486b423d847a067c2c68689172108f62c6819f04732bb41f68b8e833f1634015819f233e466411c862b172108e60cf91990056467c197868f009a137c02781ab00a208f41f1823916810f8e1f28ba8847b16340cf91990056467c0eb868f009a088411e83e5165602d4587423d8c562e020cfc58d07c2067c11e83e305a3111c70d423d96ca1a3c0288b53009a2ca4347832f067201340288257211d067e1f0819f00e108e6197833904ae2d3459190a916bd067e197868f009a013c028858d0dde0ce43768335033e2c945a78b4305a22e442ba823d0aae095c5b0859704720bdc5268b9885a31a3c027858d168601445a7832f066a0b4417c82cd05da27320cfc68f02b20a740278051033e0b445a9879916890b462c683e109ae13943158b731f4638fc84d419f833e2ea411ec68f00a201341f0833906520cbc2ba879f0cce09848038284833f1a3c197804d09be013c0d580510b1a0ce419a84e504ae1d940cf85970b2a0bdc2618313047a2dac58f8b4914c22cfa11ec32f066a0bdc26f81ab047a2cf48478b1a847b08f458e8b210fea2cba11ec85316962d745ac84ab05a208f4528485394c22ddc5e387f58956292a0cfc32f0672095c26f81ab16562d9c5aa8b4704721fd4187819f12391fd65a38b55065e0cd484a8b748ecb0cbc19c868f009a014412b86ef0dda155c2ba81d316ce37ac8f4468f87c247d21f1cb7f171e0f8c5ce458d87c21634507444789d2135c3a1824b088d16365048a1107c20fd43fa83cb16fe3da42c085631c36081434285830b3e107c3b28baf0ac6160c2c0858d0b5e1a3c317863d10a628ce3a18bac8b1b010470d841f1ed208143ed87d90fc618a42c685e78b9218c42f3458d879628cc5d087430b1928ce8598bac8ecb1d945ac85c90c6246a434747f594220f2c1f08b7f23323e8c35187f4942328241f983e1141f47dc57649a995e62b7c19c832f04b226a45704a099752271e2ba87aa935308ec4d447d18dde1bac2cf87d11373197c312499980323d12342c6ef0dda) (ReplayFast.packedGroup 6 0x137c2728eeb05c101165d780110846190c2ad8b530dda1bbc2cf85570afe162c02282f90dc50116008819f008a3d2c72c4045833e008c7a5819f076212145b985a1167500f6008844d0882067c5728423082a278200ccaed002218d430785d7089a11040cf802b17520064131866d0092098c2ad80530c6a183c19c8329065e135c01e806504ba2c8c71880451699019603c8e7b00d6003c07c8db8807b098c2eb8339065208c45828427041e28ea00ccba90b0a004431a85c9089a11040cf8b6500323c143ec87e7007a2c8c01880cf160900f630a8237048238c45a64019807a15fc5d48011084616142ad819f176601941d887a30031019621185850ab618d42e4819f1e0a17943ed403d975200ac00886350c1e175c226844103b600f41108b5f0cda01262118ac4807b00ac0ed82050ab600440cf803d160a109c78291550bcd00f601581db040a16142ad8011033e108c2f387e300331f6c7a0401180322e740088043033e1bbc376803d16f62e442b2857500ca3e7c0248b39172e15a43d085570b0616542cb8b9517321724339873880cb010c2618575033e1bbc376855716e20cbc19a85970b362e643cf8b4e807b282400ccb9d003200f202fc04f1ef500f60218b8f00be2bb200cc043171e00645ce80110ab600f45d786ef0dd6167c3168625046e18bc0ea819f16a600fe0208252807b00645ce803d175e1bbc375859f137100f600c8b9d0dde0ca419786e90dd62ebc2cf8625028a11a45dc839d0f85006605b8b65173a02dc01f803d076e1614008863115da01943d182b30022156c021819f16e616c43ec862900322e1c2bf86850f263b1c5a64019833e006485a8bb30afe1a3a159cb9d016e00fc34185ab0dc501962c286310ab6067c7a8403f807a0edc2c280110c62156c0cf803f0fb61f643d1862900ca01240ea82b315ca2bd41c7856915b60b2c56e42b380921e8c008855b033e0acc7d08b4d16b60e3c2b48aff16660b2e11082ca856700443d18049033e0acc2ad8b5b05ea08dc78a40498dda1ba402442f5970e2cb41c780591c922c52159c6e917721bcc5014065833e2b840ea85b3169100fe008855b0b1d00f61db8585002218c42ad8043033e2dec5b08ae7007a3d2c0cf838f160e088401f8e95172e0acc2b48b38807b00642c286310ab6067c5b88f130fb61f843d182f5071e42d4583841f00622c9401e816d00c90ede0218b8f00bf067c02f40b7973a007c05b83ff23ed02de05b8b7e83ab137c2729082816f067c77487d90fce2e7400f8585002218c42e480d30c2a08dc11d8e3115bd007e0218b8e8023010c0088b7b172642bc583801f03aa2e443b18b6107c62e541db8ae70af600ac0ee819f06520cbc37486eb1dd21f6c3d190b5016e107c59281e7009a47c40358b9b08d21f0c187839c87c742bc583801f03aa2e442af876316c2067c32b81e7083e42d43d187db016e2c943a78fb3169d0ede8578b070ec603245b041d58ec62d848578b070af619840ea80c915cd09d68448b9483ab067c19c832f0dd600ac204909708861a245ca4011938e2ea437786ed0022167c2ab857b1759051670787d08023214c008405f87fe278a008c1d500be09d45b481451bea004213ac275178642bc7c18b1301922bca13ac19f1dd21f6c3d18bad0023067c1a483b3002242da0eac19f06720cbc5c18b8516be15ec3428b4d04b208ec3e789ad00820ffc572405f833e017c0a285450af61a1425a41458abe067c7d28b6a80bf271c0cf86ef09d20cec26f84d700be2da4857857b16021a14730801f16921b643f986e080bf2ebc3ed87a30abe067c31e805f13d60ffc5d6857b03ce226c20f8eb280bf1bb402f85a30bda2eb202fc63d0fba1e0c3ec8629040a0ce419786e90dd6017c12c83b716ba08ec4db89b504ea1c9c5e6405f86721bb419484df065e139471885a71c02017c34285ed03aa0f7c1188ff7028a12f21dbc339065e09640cf8b530dd608ec78a89b7135a1c441ff8afa87671bbc374917085bf1bbc37486550c05079e37786e92375074e5628ab90b76155a0aac6ef0dd215ec111860a8087010c0f38b7d02aa03645af41cb8c5a2e120aac1e703a62c148578b8303962cdc01a8043088208840aa840e83a7079c0e58b37006a010c5be844103a62d7c8568b83084e27c20e9c1e7008603445be41cb83ce0ca426b80ed03962e0c8578b05033a42620e5c0ed0086079c5be8441033e1bbc37686e90dd6175c3b28b810b12156c32185b10fb20b7c4f689e113d6178c213899d160a088433681d30f8a1fe45c481cb1699074e0cf84d70dd213942bf81d3094a26ec5c342df8eca19320e5c7a90c523a040e586af0d621ce450c85db13f5079e0218441033e1bbc37682df03ce15d43b48423047a27820f3c2df03ce008c07680430882067c26b86e909ca0ecc2bf84a5076e16241f18ba5090e282c4f985dd1c250f8e7a28df512390ede5cf8bbf0846121c4f943b385be15940f38023008611040cf86ef0dda1ba437583e3076e2e7c21189f913f60ecc4fb85d90aae1e8431a85830c522ef439c87f90b3a2d545e086ad1d010ede1f182df008611041db84230c8627da1dbc2df0aca010c0cf86711ece2c241db838e8ce30f8c16f80430796067c5b18645081627aa1f1c62f05be175c0f38023008611041e5819f0ce2))) (q (ReplayFast.packedGroup 6 0x314a0f3cc07019a2f520edc0b501762f520eacbe1018e30f20e9c2771bed072e29084b883571aa43714045808a34a20cfc521097505561bc8fa8828b0c3c73940d98a4a035e282853881a30e0c83740cf89a236e2065c3e51a4903261a78ed8817f082c63540b79a4a0f9c694409587e6304a035c34d07b901961c181a680930d341d040459a7212ac66740438a961544303403d81e603bc4584031938222940788848803f0d44814401b8036034c0608bde803731f405d8c0480331a9c7fc40158696177c27a86fc8027140c106401180322e74008919900261a8c008919900260ad45b982b91f46174c202840307ee10e421b8aed17522e3c5d680150f1e1e32009c01123323da400985811fd6135c27284a104aa174c04a83110626390a009c01100363e8c2018ba900223da400d85d308720ce419484370462098c7d1841f080610141028563033e004c3fa8af50aba160c54586df0fb616743f185e715e5004e008801b0ba610e47d183f716e62ecc5c78b0d0aba004c3a5401b8022006c20186e280371b8c008919906520cd415f810d1ed242c419c85811cc608c42b1819f0cce2dcc19a832f0b2e166c17786eb007a2724426866f05fa09dc4ea40198022006c00c80310b56466435186e28037006400f80110b02135c2728e3f0035006601885ab089a00447b485810dde1bb47d185d3088e00643fc80428033113400885d3088e3e8c01885ab1ed20064021c84b2232280200cc44d0022174c2238581003e130401880190ac646647b4819f09be1bac272859d09722e3c5d68b6516a62ed42fd864f009628344038a170d622dcc18389d2807f1ac46d54031803e00442c684071751007e018844d0022007c021801100322bc4857874315b603445704031806200442b185810dde13a419d84df065e135c19a803f008a2b9c57186851cc2167c56f82ef15ee0b3c4d44045808600fe00c8a33002100c600c80110062092c3a18af101962c4200fc447003e174a018c3cb089a00442b185810dde1bb4018859b0ff200fc20980111ed2113470d8f29033e011442589ea808b00645dd90af01962c3a020c71115ad00fe00c8af115c242bc0688ada806300442b185810062010c570880f0c7e2bbc2ca8af2806300640088563033e00c40228041033e00442b18031008a006401f8595177642bc0648b0e807f00fc00c80110b023da40cf86ef0dda3aec5e18bbd047a386c2fd89ea808b0ce41978ae115be2bbc2ca825915e608ec52e85bb14c500c60cf803100862b8456f8ebb15e5010e00c80d70083032c5b490af160100fe00c8b57215e032c57f4031806200442b1859d2332067c56f8af70096201c57182b515ea3ce41e84019803203645b240198032113400885630b02067c37786ed05a2092c223803f080e165456d8af3084e18d40e9403f889a137c26b8537007e00448cc824b089a111c2e9811305a2158c19484df065e0cd400f841323aa38a436386c523ae476402681ab0a7d00fe008844d088e174c8cc85810dde13a419d84df09ae010200cc5d7089a00442b191990b021bbc274833b09be135c0308019007e0b4422385bb0ba6104c020c01f1cc238a201fc44d0022158c01f89c70b3e19b201fc0110ac616e4030844d033e104c4f14019803200c606b8b648033018422680110ac60b440188635007a104c2cf8018807b16545d740318022113422385d3003e0b4401885630b0216f403086ef09d20cec26f84d708261a147308a0f178100c63218a00803f00442c0803909ae13941d1401b9fd6128200cc6430c6a2ef2008c011089a0064030801f138e006c20a8e0e803700f400f89c7003200440cf801b0062190c2ad804316be2d34020803f0fae08dc2f48b848087004401e819f0032007c4e3801b0062190c4cc87a30fb6420425a8b488063035c5b3401b8036007c4e380190022113422080bf01962cac0188b0e803700f400c8011089a11040cf86ef0dd6190c2ad8043169a420401f87d9046e18a400d8427160a3d9c018854b16463e840e54043833e006401e80110c8615044cc403d975a006c00f89c7003200442268441033e1bb4857857b02aa079c1d985ed0d0a167c01e8425161e2c4c5808aff0abe42ea01ec01f0af61a14008844d088205544e38019033e2e040228b5f1cd22d3200dc01900c2007c4e38011089a1054008844d0882067c4f04019802211342208043033e1bbc37680190aea271c5bd801b007a2e4c21181d2807b010c4e38b7b0aea00442268441033e1bbc37686eb215e079c16f8b07172a10945cd85570b2e16ec55d8b988037010c00c89c700362d84008844d088218bc32581e71725006e00c8043138e2b9c7de820516f615d4008844d0882067c37786eb02aa3d9c5c98b070aca108c1c787a50fca006c317863504e9006e37786ed1d9644ac5ca401980862e3c00c803d003601145d68011089a110437786ed215e15ec0f385570c5e160c2cf8f171625011637786ed17062e142bd859f0aad006e008844d0882006c5c190af02aa2c140688b5e80371614008863b033e157c2d687db0f4625c427484df09ae139400d403d8032004422684410dde0ce4376832f17762e04857857b02aa2c3c342855716ce10945aa859f177a096411d89ae8033006401e8ba916fe011402986850afe38042d383df1e12) (q (ReplayFast.packedGroup 6 0x1b8c37981cc904f17a473c480f835e25fa404d1872142412a403c27900ad200610d84db01f23c923fcc35b18051fd618a8dec8fe70c5489647e98e4a115c2ee864a8fcf10546f78fe889170234245474184f63fca0a2c277028915263a085488fcb143c6fe88eb1e5a023c07c81370435087e8cc8448842f085c10f833c8c4f189c39047e3820a05ea2ddc5050b750e6e1a7839a863713ec3438190863318442ee845904da2004328831b0632374a3f0c50108c640323eec1b112fd1f6620585a31e0d1f5e7d3873d1ce91f4688891788f9f09ec7a447c588ae1c2a3e1c37b2065101e14891ce80b7101c02d841e8f5f0e0c91385e48f53414c25a8df28597144416547a582da3fca215c3511e6e14ac1c386eb03120324725912d02e2460403e82ab08550f561ea8410873709f41cd42d98b460b623d0c57d07811c662f9922c84a71a8c12942d987be381c02c82d885330a648464681852a434434e83130d4a1b1436e4569a2da43441ac869d09a613442f985eb0b1e1f5419586810ad21c623cfc379061241cc09c8bf500e605dc192827b009a130c8694799827a024a3c9c6ab01ed024e0478093001d1e3e0cc832320dd1e3603c8179224a009c00747838b4206023b4d0670d8a45323b2c52902aa0de46f99053096a069a376c27d1e91186e30d85408c9b1aac86a448989123994813448b826e122a2aec107033223ac7678325011e447c09b800f064644940d1421b870644440d140e19e920de41a88187204a411c326821b05020cf40709110854f14ac153410186a20de408043c986be14442ae819d006e3d3c1e485790d11122e1bc86ed1e59116e11e817088570e1c295911705fd0efe215845b0915042e085800f077e127a3b1c6910c311d3e019879c8e970f5c1ec854b00060f123a1c3c51fc116ee1ad8dbb011a36e404885ba8e7f140c29c473987860f040018f868e3f140c86f470d8a023822383ca630146260a24cc4330932388a380c1f904f2463237ec35f0a2241d208cc02f235a04622d8c43723f116261af9208854f0dec1a9850d0b1103d61ad819a81e70a2c15340f18656379a077c0f101de209c07a887081df03bc07988f681e3234c43080f114e916b62d885ac8de7165c0128f6c808f011c76046ef864a1c0434046ed89a2069a331c66320491b0e29090d88d5f13d47f68fe885d3380490742e585d20b9419e40cf819e069a356c40921410fee016805307f601ba347c0252339000636e80010dc51a261af92128d0b001c00181528cdf1cb4392886e8c4b0c1c337423d869a08f21f7c1891bb902561f78094882b1ca420a456d861a189202fc02900bd03fe00380fe883f0dd420f401986b200620e7c56d039d147e28f918e8ce30ffc78040158e5e0052103c211040d084e133821284870da4121466f86fa43ba2c4c5891c9519b61bd825e8cab445c767464f8516474a326d1e706a6144416591048c97146422046438e4a3f3a31fc52320bd18ee28691a2833b14440ce46358e461c520b6c6650a7905a60b68c0b02d22faa0b6c16d02ce32c2318c63102c2059c651463197d6056c5fb403d994200f40b18bf683b705b40b08cd083ab076c0ea462d999633ca312c1411da51856231853c85db0c8c176460b8bd6182c38f84d109ba380c19385d48c170c8c1968e0309aa1752303d1111e6d180e3538f848bf7022404388c88bdf11844c145e98012000c04c42bf85220c1415f45e78dca13ec39f44cb8856132c24545e587063a922edc2010bdd09d629582748b770e0c2dd45898b121c722ecc3510a0a33342e98db88203373c8a4810081ff003400580fe8ba7031425a90e28b9f0c4c0bd45c98a4603da250c4a1210a12722ddc5251d4a37440d345b38bae40f22d8c5b10e461cac4ee45b194321cc44ef45ad93b6285c3938a148b4f148c05845a180d242aa2c7c70909a21f5438e458d86ba422c2ff8e030be2155a2c4c59d1c9a380a1c0c6c3070115fe02c83d88187030c61045698c361a922b2c5211e15158e6ec8fcc8abb00cc87e83c90afa1c32197c34d065d15161ed85510839150629386c10e3114fe1838e248a6f11dc274c4fb1011139601683c289873d5c17881ee898310dc772431f863e01c211cc23913c512d603c802f1ba112961f789e2884f00942ab433186620c9c15d403980723da46f28f70839b165c0e685c6807b32845f4815b17e500c601e8030884b001c3f44423884a109c632842318b5109e21384291ab910966c88c6b084a359222dc7b70f5d111e2918718888714ac725444184da0dc47fa440786ea101a20fc3031c49105628c8714881f0de4127440786063e4a1f1cf3f06790f762e286e087a30c3c835429f853e01ca1dbc4f51fda00521d9d0e7062a41221d8c3510b9d0e8e27d847701e620221ced1330ee90e561508d02871f11c46cb434b86f640fa19dc3ed18190ce61c3825e866b3f543ba432fa2460e72194c6a321e10bf62fc902485eb17dc81242d18a220d7c812912905a10b861ae85f90e0d0b7e1ae8fee85a317e486e42cb8bf240f20cec35f0339094e1a6825285670e1c8374275870e43fa12cc347072a3fa2129c29106060afa125c29106060dd4176423d86f240ca11dc65f013d08c6355851908b5083671d85328417082c5eb80bb187d082e06380b517c5079e0f380c701a6) (ReplayFast.packedGroup 6 0x1a5c87a85db0aad1a5e3488e3c8c471544311871a8bfb17f434b474986ce1d223eac13b02fd09ae308826b1a811886148917e88a30e14310442d88a210b207dc0fb0212003a310c85309a2416438e86210fa929762828182907b21a40da883c89fb13f42ee8319016a1fb252bc32703fe4412528c3d70afe29362cf8e0f04b515d62ba82c294471b04223495791ca1cd447f484f920223042ef88fe8b1f04a40938956899b02145114359a1a21a741ac91310622133434541fd91da1cbc47740e5813e43542ce852b06a61ba41bc8189226a163c3ea884f1c4207f4890922d23720392525c96b0e5e25b2257c7bb095d1c661a68fe48bff1a6438c45f1899a4342221c52b070e444c79b43e396163bd203ec52b070e452475c8f3703121bac1a9844321ca01f41f1458f86aa1a7486885ff0be2163a51dc3531fc928d61a88fe494673714510cfcf11c528767e78a849433145c5694a1190ee1ca443d4a0f838a21422bcc5790afa48b2506c9350bc62642505c37d1cd9282604488bc93ef1cb439a8ad693e7177444f486b8a5a21aa3d6c4f30f621eb481649ef91721c9448649ed8bc23f6a4f2c455121524de0518984907f48047ea8e5a8fc7022490147c38bba178449b44cd8656133225cc83f0971192e04380891185182e391903481c3433c07043198e460c62205c40b13c9158e18787e2833b182c0ce43658e52192a1b1c36506c50b8689882e085331af414c4549869a1f0a103c6e5040d0ebe27f856280630564018439da0da0e721d6c3af075a15224f5ca87204628824f3c1c711012796513826504e2295a4f0c611155527665568a990f82289a365c2950d42155a205c27304d209bc50e424f8cfa093a158c6cb236508b670d82b104590a968ac8e7a84570d3c205822a85470a8c15249d382ca336a4e5c4d11d69272626984d1097507ee0fd8080938f00b4014849e9383013c0298ffe907f20fc25d49bd887208ba4ddc0a314c926d64c380a314cd12f64da84bc88170cb41d040d58dc6102c06a8412936f26dc50b8725142926e636280250b8d035601680d4807700ec6aa49b78e5e1ca450c49b59f3a12e24d7c5530b8d26b60fc915300de00ac89f49a99f2a12fa0c6c18b031926767e3822e933317a458b4857925e1c9449641ab8cea06aa42ac8570e4a21524baccb91832057466d497189a61d9470584b892932844557491d8e662b5247bcaab0e522aba301c4791e8d1426284860291d31184555487190e22592469c6a10b7e1b8a458cea31ca50d8e1b3836312bd226e139888784d2298a325c4610c951a5e2868696910b115c47c487d89ee13c4474487589ee13c448248738d5e2ab2438c0a314a5219e25e84b9027e3bfa431cfa3045d218635486d890b7057c6aa483b84e609a44a146518bba09b432847e788c2115c54f47a98536154c0f9456d991e383c2b6476589a63e22380c5d50aad087e800821e8d9b1b3436585568677118422b8ac4856f1b6415b86e0812b306c04a833b1ab10db61b3837106d91bb62de85c30aad11fe23f84bc8d7f117422b8ab88ad7383c72a8df08287023409f81428a53115c564444195422a6c7f48a6a855b0cb48a48e768527115c54c427d900a3fa455241018da641a207ac30f0d161a748688ff30446485a01ac03517a200d407a81011fa620e207ac1010fea03d20a1c135001d040601a80f50202050c13e852d038a06dc43587290e5e2114802884284fb0b2c06481c5036e21143928842828700d407a81011ffa06dc336901b021f043c4c9872f1329043e39287291321040607a8035038a06dc0a18101106a36f40db81c5107614b43369133108a210c3f4886b04fa3f62080c10f0201093e73b833c828706dc0e28035107a03d480d80f51ffa432c33681b71b7a00d40a1897b127a25e44be89490fce25d20a1c03501ea19b47fe814282ab003c2d0905c828706dc4c281b7127e260c3f48986820304141499037011a003c09f85ce81eb06dc0e38965006b062429481490ad60d6c6de8101070607e46e781a7014a1ea483b8091021e065407a803509ae08ac119833d04f23f0c7db41018d7e0de4870856b0eca0d6c0e28101073e093c0a1817102aa2214397888682ab1c9439488828203071435f810121c219b443d4101838a1afc080856a828714a41bc81a7028645240c4810f1cee445c6fd82ff09ae0aaa080c5190a520de40d381432292055487087651b7a0d6c0c486ed10f204040878e77222e37ec17f84d7067a0ab441685d710ba21cc2208876820343846de810110c6219c3f4885a8203438442e8529020243846de870110ea1fa443e4701a1c23fa44018dc5082a21da35fc1c713ad15ae2b591fe8bf3071c473456ba1c220821d9cff320060eca1eac0290ad50676288819c81c341e42888f2d0dd23f5489980e10eea037c795435d8b7a0f52170c35d0bf21c04170460b8c3e182c82f84d11e361afc35c871b0d4a3c0a3eac5ff0fa91c6e3ea871a909f17fc04f884d21a90676429838506be061c3749133109e41a481286910d32010c87a91091c5a0abc14d92150339213e1af90691e9a3904348884e90a717fc2c6908b109f43d435f871a909b1ae487a45a58b4a1b3a425c38303f20d6c3fc80cf0436444409b914f1b9d033e09880f9019d0b5e16b88169093153c78748478dba))))) (q (q (q (ReplayFast.packedGroup 6 0xba2160c901110a1aba156ceb902460acc88a89fd0be2193428b8de10f7e1d143c587cb0f3647bc299409b837e03ec0738e5b0566026c4fe8eb902462c2c32688831bc237fc29940fb875606fc07381c7055a024416088e721c223f448a84570a3203ea160c1c701ce145c47388f9219e230c486888b0e150ab6068886d038e039c47382a7219e1d0444182e8854f006446b410985f61d2207dd0e10d5e433c48940e790ea06fc48282ad1d72048c159852b0212039c4fe905f012243543558de101f61eea073c3871d7214ac37581890a1a2c2c31d841b01cd042675c81230566445429582a713fa0b04313851702110b0615989fd0a2e006414a82670c4e1aba153ceb902460064153829513fa145c2f8864d1bc21efc3a2878b0f961e6c299846111d90ab6482801923fe0ab416090730e8245648db811f0f3d0ba6357890c858343848f389fd121e1d040488a21102a20147f48506855b47fc87089fd23fe145c86783b6852b071c4684267838e23ba0bbc71515a9042629987c70f721e4c6f040fb900a3fa448640a7955a14dc553409b8a2e241a00cc019013613dc27a84ef014e3f740e2916d1061029e00c809b09e213d40539133038a21fa053c4f109ee07144154019813613dc27a84ef053a376c0db8019012245b444f4019813613bc6ed81b709e613c427b84f5014e357c449889f112e0c3c2fe86a7003204340bb8e270581029e2518383013613bc6ed81c71222439c43e409b880e026c4f340a59eaa175204dc0a501363d6c81b8ddb09a20c4c14e809107061ec46e7409b814a3d6c14e809b04ce40dc8c39215020a0c4c31084a9014d026e05282bf1eb640dc8c39215020a0c4c04d80a782ae05ea04dc0a5206e3d6c1898105057e0604013809b03fe3a9c6ed84d109a60d5c0db82950b9e029c8bd82e906561f8a053c52d0bde0e3a052c313080e0a746af80910946029434a8f3724520424160802b05590296203829d1abe02441c1906f113a11ec4fe83130be23f3c35888170e8a0eac6f081230346029405380fa911b071c14945f1838e237a23dc1bf038e23c216bc2d71f9d101e507834d053a0c3c2f8888d06f202448378deb232e101c2a4847b020a376c7ad82ff09a2457c3d8cea7055911ee4fe847b0f6225260df890a8f6327f400a880d0f62145c4a4447b8a2e11ec40c87b11293189c299488d911a2f422f8c88d0be2433c28345f1836e0c3c2f88a7e918f06fc463447b837e11ea469c4a90ac51f8e13088d30c310afe0828357030e0a441be863d057d158e189810505fe3d6c8c392150c42055c2b143b78c4e0edc48547bd84de2682284c7e323e624c21a4c6830f7905de284810d230a1a9c0bb82c110a60d2248ec1f304b51ade81b8f5b242a461c0ab46958d2a1ada156c0a5014e0ab244ec29102720c147449073014a03ee07d817a911706fc44244cd810e133243dca63123917f62a5854d0bf921be74c89488cdf19bc43d486d8a32286235bc6a121ea027a322c3eb1af918f635b86248c6f44ec32286370c7a367a322cda70c8a3682421c0911d05083628b8461041a43a23f6c8410e5e210a35ec54f0a961b3a340c6bd10da1cbc4374267821e02440db897e821f298450f809114ea043c0db8a0f22c6287c04880350d02227453f8a8b0e4a06fc445410f836e00d4087866d0ece099c3948a8a84cf06fc133410f806a283c2799055206e043c041866d150e26444ca87c30fd92a2e0df88a0913b00d44468a0e8d031a04507410f861e41548ee810e9117222c3e0889e84cf222c450889d06e2099a543c7c1126a1fa449c4a75836e29d2122c265048929d65308091141e00d453a81bf111a224a53acf5b14e92a0e7cb855694ff06fc44f4a75837e2252535c9870c22260a365c307234d186e14a86c10c36150430b86cb0aae16fc36c491d923a2aaa531c72f0e6a2ab2530c1c70122478250fc091036e24fa446c34d0626041481f82ff06563eb2390cddb09ae04140c3830f069a0dd414883b1042e3d62261c1b7037e2232156c0fb0301092e261824a849f06243fc835b019e1f4c8a4916b055a093c0ca833d0e423edc2a7831d1da9237646e817e8cff06fc468429b8cfe0a6a4f5c087010a287a4f2c0e10eeb00343ba49d194fe1c9453e406da2b201b246ed1451e5522f639488dc812302444df45c194f61c9453c43b791860edc48643bb8b820eea313c1bf0c4d1d4e87089fc84cf099c3a94091917a071c0df823d0121232646485328123239c08290eb09a20d5c189809122360cac8bd48c98f8e1f246e288051f9e27ac54148bd838e08f44404865838a21923a9c5190c2217843a9488393ca23e235ec7350e66220a313c461121515560138e8e890745644c742759d7204c479b82b30a561bac0c4850f0aba09d403f84ed0906153c2a985550d720c74313447b91923f3c45e41a58d7a11ea048c105206e43ac048808d09a204dc0d2919502ed141e0df890c89033d6c24090368217141c08549c3864a3cca075c32501d5214e003800302ad196632c809e8e3b34d460c471b806e0f1234eced51d9a1aa20b5cd4f198205ac614447d8d0a3a4a0f8c30d03e10bb619282ec852f0a5c07e847c888b40642228eab0e391a5e4e1828b13a11a2e18885f186a61a2c34e85f08c4711e425045db870a3d343118e41064a) (q (ReplayFast.packedGroup 6 0x541f1801510710ede13c8df084cf0ea41db40158a5a005419c80b88383152c23283ba802b00548fe87330382099a00ac29d002a478a0cbce951f82065a221c1b708850fce68a8d0907e62ffa221c1c7127500560c381590dd62c2c18e838705b23ae479b854f0b7e110c00a9159067a0d6c13f91e903ae120c690839113ad120e7b28d31180a34a48668cea889f48344ea43ab889e1cd41d5445d903a1fda227ca6f0e6629f221dc4db0ddd06ee0dd8680886b22f446c441b93a21cbc3948a80882b253c397894c881b236439788da87730ee439a8733148d07f60fe87350e662462203c8a10e4a227a16cc2d921a90f760e28e85038a21021dfc1c50d010ee6516872f145d0ede3438488875729c43978a6e81d703ac767438f85ea2ab21bfc29b012220da1b6c1ab135e1aa21b4c9e1155d0d261b68a5b06d22a221a0c9e114a50cfe36088670a810b5e35882d684d71cac13542e98e4613f2079c4fb01e501f6867807c8583083c48b42178022085a14dc29d108503a6074829a856710d424c42ad89a225c2007c5a11baa003a153d20d13c500060db800081ab40948f3831507ba17148338ff30b46199406a4297a3ce15e41e0427594122382118c1b714fd083e0db8766817f02fc8f2820f0a8d02fe67d80bf1a65086e0db81f1837e223a0efc31502fd068e0db8962826f06dc4b34133836e25b2080c96712c213cc22783a902021f2429984c9098e0efa080c7950cee132a07ed167091903ee21c849e8003000449240f794d624fa073c133052d01664a68951082a287a000c00100b203ec07380cfa1aa0c5406740e7800203ec79b852b01ce45640488eb901fa01648709115003214b4238833b2196027418a80f718ce1a3c6a480c703be308c67b90c7197503ee00083870a560164073865523fd039e00080fd0a5a2c2c238833b1b2d033e347831c802b04e48cd400180021d4c02c800113fa1e3c8ff4001802a000402c90cb038e266a00ac001002a039c00c80592042432c07d8107019e071c8f58a851d9e041c0cc8323064a447c0808123219640847e7828b102a0b5440282f903023a9c6e784db1d361a0c74389dc82630a2c17d82d482031e340d140eb820e142c74d849f0d3e486a073c00100b2432c1c7401580b21574000c0eb0002005422b8a36802b03ac04e8015010a31ba00ac0eb110a00060df805901d6005429685f91faa0c5441f88b922a20cfc45b800111560de47f9827b062a454419281f1067e48ac34180e70df503ae0df801523fe0164254810108ba03ac47a4101a3fe016400a91e7095214b418a9151067e22dc00088ab01d70c541dc84650b8a1f641ee400189ea145c00083490a65005602c852d01fa005481090cb0c1211c40758101038e28b2080c60901d6040422b8d9b038e178c55a4101838e2a7a075c4611b36071c0758a250bba28ba075c4611b3617842308d9b038e177c5504015837e242c07e91ff06f2439c02c890f062a0cec08088e302721f4c839817f09b61344050806101d6005446088c7063222ea00ac271002a1d3406d81098c9623e2080c90f054e3f3c40a8805002a23048d588c6802b201400a890c81d705fc4e380ea81fb01642ae81bf115d03ae10d80fd02f5039e519880281370d04084405981360164075845b01cd03ae080809b00b203ac159812108b627f409881c713b104c628b8a5f14361f1453241018136016415989fd0a2e03ac090845b16160cec08086af0261040602c809b08b6006407dc1c714d903ae075827480b3026c02c87f301cf071c55240a781d60e0c0c486e920a614448e4835f01f244140ff833d0cf241a202cc09b01ce016405380fb020227f404d907120de0c8c88184d3029243841b680910a323a743558713102a20147f48131838e2ab2080c101038e1fcc14941018122146427885330d5e1f1c6e28fcf15261f4c09c837f20e60c342688483220637ec192813704620bc207dc09b00b2162483889fd20a603b407390cf111a11dc28c84f10a660ab43e440a780b2039c053809b01a227f41c184f101f6071c81f85190526232207dc7d302720c3416084d1020647440cb40cf861a471a053c09b01a227f423b805901ce1464278905320f20f2407d80cf0f6619dc091816f0f721f2425685330796113420686be80b3026c00c850f01d6029c838906f236e0c8c0cd8093009a01648378323027643840ac87d5097e1b5413f91e91b9234f46768c09219a34aa053c1010136071c3f980eb012204c405341378a3221ca098c0ed01d623ac2878f231b72023c1918137034644948a34101813623ac07390531be603e40478093026e04c44fe9071009a01643ea8101097d04c628c8477038e414c0768df301d613c486782f508160a0c47485330f9219dc24686830d1210ec69640eb91d6033c09887d1026d033e1c1821b034e03e406784db01d5039e04d82e9038e039c870907101a22a8c5188a5b0b121f0455b40e785d2026c4fe84770a2e13c429485330f9219dc07d80e70d5e2b6207dd05301da03ea174c09b05d243841c7c1c713bd0ba628789fd08ee071c1748091071e2abc56c8f2d01da13a21c7d0cf155d0ba63f28aae85831f4c09c8800855b19dc07dc48d0d0641a2073c01914f5026e0df8905037e026c04880fb0566039c72d82ad219e27f428b82c108ae) (ReplayFast.packedGroup 6 0x27f404780ff067614cc3e380e11b8a05dc53440e1802a0834532408f802a000401a89fd1b7a04445658ab5026604841068a588033071404f8101003220a4867820f011e130c1bb81c0811f06dc00a8001006a2264300883f04190066080809f021e37cc00c808f01c23a0a00cc01502a600646f992150669054e7e98511208e07140db886b106a16cc1b24101813e239c0e2886920a603b46f9808320f206dc28c80150002044407c8dbd006a02343f389fd020204849058015155608345294101a41600540358963020214cc3e38dc512a60c340074121802a212c000409f80d62b640db81c500d6027c23d8833219e228204fc09f036e0714035810f108a03847ea91330ee9043e00a901b000103f61398a168023212c0fc835b030e03f44a38105060a3d640088a0a81ff00543fa800081fb09dc1d840a780d62b4204fc06b155d025600a82fd00010226487806b802a14b4035809f01fa006404a8b0b0112191c81b8838812b02540358a60813f0254375801501fa006404f81890a560e1c0488eb91e6e06a416d8ddf222200d40a983130d2a074204fc0fd00d6071c2968647002a006441c9037011a020c01a89fd0a2e41546de8355013e2b2c08280a7026604dc0d185dd08aa14cc3d683130f9220343ca86f7085a1a0c4f180ff0f0503f60e38015012a01ac08780fd024200040e2885e82430254048884b10c903f604a806b01f9043e0df829481fb071c0db8946812b071c0df809481eb145c00a86ae812b01ac04a88e6819324dc4a240c384de09cc49a409f833220e204ac1c7013e01ac04a80c31101025603589fd0a2e005441c80011b7a04449058293026e11dc3578533026602543e440c3870e14ac14e86eb002a0004425824e814f06dc4b5409f802a283c01a8000811307e41c2861f100d01ae0358fd3002a0004232845b104101ae0e28851201201ac22d801500022082035c06b06f602241a882810741022600a80011c8901ae04f806b011205c4741409f813e01ac1f1409f80d6391a044c01501920062035c0150192000200ac0a7002a27dc03580a711ee00560e381b700d60054044809f024244cc4a3409f8112029c0db806b002a0eac52580910d2a0efc189884b09023cda044c06b0112027c0618451144d030e03580150122357a04fc0890dd6029c0db806b002a0eac52581fd0772024434a838303760b6c18981d10c0d022605381b700d6005429682050186043c07a916f013a06fc4768957112209c40448091013e3cdc1288471189d03d603580150cfd030e11880a7814e071c06140a781ea44cc05340c380d647f2053c0a7018503d607a80a7814e15a407e40a7833a1ccc0db80a71309067605381b700d62592087c46100d600543f3916f14dd03d6035886e818701ac00a8a7b0e5a29b2035c06b0186043c0db80f5047a0f7207ac19d018603d40ce868b0185067603589b7021f1524061c1b700d6075c7ea810f033a433c4f2806b021e030a0cec015129a1ca44a8410f83ae06dc00a821b033a07140f890cf021d086e0db80150122252a0ebc1b700d6005420d841508b606fc20640c3802a06fc21a406b80d60d640db81c5002a030c41b837f0f9e043e0df8822818706dc00a806b219e252a035c1d700d60a6c7fe801503ae01ac048829b021e158c061801503ae01ac04881b7037e101a0ebc0c3002a1702061c0fd0186458c00f829a81fb029c00a81b71295030e05380150a92086a053c0151616024204ad0690cee1a0c07e4015812a1ca439a80a7002a2aba04ac0c30e5a025400a80a711ed030e04a801515ad029e0e280a7012a005450840a7812a029c1d981d6814f025400a89b6812b00541518095014e00340e2866e814f0254151829d01860bf40e381b70582029c49042c1838e0a8c06190670b7237cc041905305a201ec81285eb0bae41a434c82fd05ea16241af86e9012a061c298852f002a0b048398349150a0a2c55786e71532294c51382d9868a099421742c180fa0e248c940c3802a21bc04ac2a3012a003400a81c510aa02560db82a306a214c400a819917ea3fcc18a8ffd0fe60b048f3902505a241e406a90670792198c3b485890cca002403789e313fa02542d1892f123e1ac406142c185461fcc0db801510ad003600682d08547005415181c5037e20a40ebc1d7219e2f42151c47b0e5a47f20ebc015037e27ba0cdc30d0f4d03960d586bd0dc10036006839c80fb0c3487686e0802b14b400a807d01ca066c228819d0bb6357c4128471013a435404f8eb923421ae487a80250d322f3c0b986e2833706dc0e3853101ca01f400a852d03ae0484288835f204a066c22180af12d621c411390f904da31ea0ebc1bf038e01f447340e580fa005443d407d802a19b40eb82a301ca01f2151c1d708b60054118c9490e5e141a0ebc37b002a075c1a8834b036e07141d087ed033a401414041d786f6005429682c12482070672390e70461033e027814e80ff118422b8978802b0054241831d0bfe120c585831d0b7e005433682d9013e185c86a859d0a5610ac0c4837b0dd60a74296853101920f8c87f91171e6e45247f98315019e0014006807f0476196408f81d70cf633dc27682a30a26070422288ab00de35e460f83ed1b31120e00a846597a20d2c7414015802a071c8f1812123f90eee2668274802b))) (q (ReplayFast.packedGroup 6 0x6d45574089867a3edc3d4881101e101ee8b0846c802b005400c9057149201ae00c9057002a12a481d806b011217641a88fbf1fa2401c29e8ff3062a03e41ba8497015e01ec048880b1ffa119c40440919296028c06a8a768113006428290df0032415c00a8089036a252a044d05714d901ee00c903b20ae005453d406b8032415c00a806b14f2141481e87a5076501ae00c9057002a01ac38f8a7880d7006481d850520ae005403d835b1b7603d46dc80e506b614140c386e92116409410e806a80f7038428d801920ae0054072903b0a0a415c8298df3204a175c10e808908160a0c03d8091036a253207ac30d0a0a415c809813d02fe014417986c70b1a03964a781b514e1038600c903b20ae00544a881b514e5005600a80a781b2006200ac0151249027e3988727132501d6000892880b3041c73a830d014d00560da8014806b09644c64015802a1bc414e84a9006a016403a8351219640ec5fa8ff30a7a0c5433380e480eb016401a880b01ae14f426d846701d6119c3eb80af10e22a9454c80e113c50166000801500220d447f9834b1fca098c02c8929013e00040518075151d029e073879902f501fe27d86870cee20142f3848f08420c6a03ac36f030a0d1c372812d05161ac41b587170eae1d6c3ac83210efe1e2411f8242806b26c400c803500ea40ec03f80d70b4e02bc3838a6b192d01fe03f903b06a2005406b8315200e14542d3836114d6261c31a8723102a355c5e48213126501fe4958dbd207600541a380d70a2a261c305892280eb00d400c8015068e25ac81d896f0a3601fc3058962806b006400a86e5030a028c1b7803506a2432c7df903b01063fcc06b831504c6169c5fa80af014e01d4548828b06d61d5c8df8a4080eb0354568868709f601d452240d58c221c8c64f40a786a22fd47e880f901da3efc81d90cb06de028c28e8185040a36f40468ff107c216840bf812303421d5c3ae88051032029c5488acf0516201433b8785068e11dc34384fb0bce0c6c24782a9084242f2053c63515a20d1c343877b13f501d60fb8778806b006400a903b00ea0a0c20580a3006901d65558dbd0222147414e8aaf0de20ba431a87231bde110200ac01500ea03540da894480eb01d405380d501fe202c06b853d12e6136c057893708ce03ac4bd80f5131503fe0da801481eb1f5c070c3a9190903560538075002a0e2c14e903b1be6414c812821d0111029e00a8001130101d600a8075012b06d44964075802a0e2c1af8075013e333481d8a67036a250c41d872b01ae40942d3822701ee350203ac35f0a2200541c58019199a06d403a870f0a3609a481285d7044e024406b85a7015e29ac3838c7e81231fac135844d0b4e14ea03ac015003206d41af8ccd071609a4812903b044e035c2d380af136a03dc63f4015802a01d4048809514ca005403a8091012a26141a88bf506e21b9c0c289bb1ffa2a4c145836b2382290a04ad025012a1e9404fc00113650256829835117ea41a415786e9030e37cc812821d067a0d843d28001204a175c6f991e705960d4414e8bf50106432c37380d5140e27d434b89a313d213e422982d8812301d41d98a6500ea0ecc496801500ea0ecc1a880a317ea023c38b8a92811f184456a4075802a01d41c7807f9b7a102c141807b8e1e02bc058834110e231fa03ac01500fe2ab4387829d0a220d7c8108df320a601d4808910500f6022681285eb20d215dc1af86e9030e419c34885b900fa01aa03ac00120a603b46f980830a22146c3738969153a2954558818506e6028c23b84f920d2409416882df0d06175c03a8a2b068a09940fb8fb1042a0a3c14687730eee1d543be84cf0f6e06841228417091e04ac30983ac80ff005400c8aad1be6414c07c9025043a089c834907906be1ba4387829d030e035c3488ff10b4e01ac0578871061a003c046840b068231fa035cfb7244500d605780b106d231fa00ac015006a00541a88bf5030e1ba483490251be6414c157821d067a0dec1d987a500b30004509403586962b6200cc00113fd0056557903b00232aa4000c1c7037e283c00a800100221fd400880150002006402c8ffd114622d400a800109ea00d44fe820d0111016600880150032000401a89fd02221fe46de80590242024403580ed0a6e01fc5618015000200d44fe8ffd002a023c40a880523562b3a047c0a7159e190c1748a4e80ff048409c83090fa6134446e8dfa80d7122c17f4059802203fc00a80011b7a004400c81b700b23ff403f4059836e00540008dbd006a27f427a806b00b225f449e820d1ffa25e202cc1b7002a0004088806b00b226344a087e91ffa262202cc01500023ff400a84f5000200d44fe85170a661f1c6e280f5036e01ac02c8721011e264c3218a90811f06dc00a84f5000200d44fe85170a661f1c6e2806b01ea016481b87cd0e8e1f244028a1f0bba19441368e5f0c1e194c34185ab07a208841148636802300644738015000200d44fe851709ea01ac0888dbd011e212c09b81a3036e115c008408f802a00046de8111006a27f48f080910526023a008c0f50a6600443e38dc512a5023e07a8aa4803300640478821003200540008ffd0032239c047c08f01c2023c00a80011ffa2ab2047c0950019006604f8019121a023c070c1c510f1023e28c8015000204446de80351596) (q (ReplayFast.packedGroup 6 0x8fe148837504950256805809484633ae402a8f36843b390c3e9864683ef087442841f1a3f607c40fb8c14845338441ed4125824a163c54642279f9a046a10ec11b02d1086e28180188287086c0a189a713f1050e2ef814284372b144d285e3142904ae102812a842b0814325808511e5084e109874282cf059c0b08ca482b72fbc0ad8bf884273f8401b8dcc841b32d41068cbc841f156463440cb9a62032c694420d87ca32ca103cefb0a7107f6673885b1989059666b8d4502ca30520e8c1d1016107de1f48c2483e30fd432241eb80ba0bdc366878683c7184450241d783762b120e8cecd038f030c7d541639a9e058c67141c589a63dfa092c58f024a25da0e0c6dd039a1b8a0dfc09f1321002e70a8f9d0016000c0bf81790626047a0ddcac90c22297a0dbc34106d2296a0d4c53d0031068e27f801883431d9474f419d85ca40c20ccc1b110a2006482b81af1215065e74f8018832b0f5c3c3859f088d02de05b8c04830b301469483ed1a6105de8fc886282e30724836811c82a721640dc88c2828b1c8c1d141438bba28da03ac1b900ea040c0494075836201d209ec377069a0a4431e82bc826f091c1724133801e29744fe412d8a9645ca095c5fb010a240a090c8c10bbe2402088c7c31262177c4bd410f941a25e2084c8c513da23fa083c1270252256a082c5390a4227f2081c5d9003104060de809281ff1024852400180021cda03cc079234903f62f490a081f7148438640f98c323d5412e40eb92da1c8c4b540e181c222a2061c0c30b86026c2e280eb21aa1b5437a89d681eb06bc46640eb924a40ec0d788ae81ab238c0d7895881873aa406180d50e62280a072c10901c30214043899e81ab171450040c38b86026c2e280c3110e14f481d85c3013617141c582850fc2102460480c70176315c1528c808187170c04d85c507160a1413980d50186315a06ac5c3013617141c5828504e614f420480c71811030e2e287e1037a035413985bd0b5640ec456809d01860d0c45b40d5a07622d204dc09b0171030e281858c81730e147da409b909a416a04ac3231edd024e000890881232ff41ec8f1d23be05e203fc5f70c76272c3a7901880cf10e47d340598e3a01646c783f11ac501661fa921080af003c4fe804394ba006201ac7f906b636e40ca81430ec900568798556801f00540078105006a0ddc7ad8ddb028a0c3c17f84d122fa00540078035028a234a01ac00f020a00541898035206e3d6c6ed84d100860e0c8be4043806a003c1898015057e041425486b702f500d6007801520ae212c05c400f802a41040078035003214140da90df129500d6536800f802a4104007803500b2010c00c880b01ae136c29e846701d6141486f903b032e0254087847713c606d48f6805706ce1c9c12c839509d1015e49c805712f9016600c880b01ae136c29e846701d61f5c00a902520ce41e46f985890cca19848c38a4d00de0a9a021c043006a0064007880b01ae136c29e846701d62ab45528477144e2a5c54c805789f6099a021c0350032003c40580d709b614f423380eb0fae0054812906720f237cc2c486650cc2461c526806f089d00d600c800f1016035c26d853d08ce03ac28a850521be40ec00a835b20260b8413c8db901da00d4021805701c21c9c02c82fb0c9e03cc4934057802a141417090df0129010e5578aad150a1ac44b28185025a2a9454c847700fe12ba01ac37d061a04f44d6817e801f006481d8505001e437c06b853d09b600d46de905100ce015c02140678a0a041c07d8ece80872abc5568a8501ea035201ac019001e00d402180910a0a437c81d805781c2024c0614035812200642828ff121be003c81d835b202604446dc806701da039401a805701271c9c395809280af00d404d82fb00b100d601a8057036a027a01ac36300ae2a5407e80348123006428290df001e005407c8a57012206647678323230e0a1c77c40918032003c07c804320760242021c0151be640947628589230e010c143891c81f300647f8800f2076404c088806701ca02465578091155a03d63918aaa81cb14142c683c906b9030e061805881ab3f3c13e8814806b0bec0da80348137024404a8059036a026c07982731311030e0da80c30135028629287ae81232ab450e8def0121024e0da8990812311047f491ab156501660da8958801f0064282830d01ae14f426d800f020e01640888ecf093e06048c38f6a801f006406b84dd0a7a0c342828015001e36f447590510c2a0a1c049910b030205fc25a80910dc61b7401281e281233c34832844880af06d44ca400f8032035c26e853d061a00541be8fe7207614147f880e514ae035414380571cea333408180f9064a003c04080a101ea16b4143819701220d9c04a80ff19da348c62b8b6f040e06d448d40ff836a030a07ac5ad155e03d435582f1024603fa07ac0f5155d015e186837d230e39e402b825710221fbc0d586a90d5a1b74175817e81ab00541be8ec5050e1bf2049c30d207603540808093064e3332087c1b5124d0406186837d01aa095c12e88110fde3f2c35486df05d605ec0bf810300dd03d64ee896521b603d440a40ff955a259428f875701eb20142208fe9204628a2072d0131b761fe4046800b001d03860da892e812723ac049806f01f2060206ac37d03d61e047444091930e) (ReplayFast.packedGroup 6 0x6660e48018832718ac880418b9e3a3b6c02c41858ae61c6a09cc4251d2502de4f180b71c720612064c9bb0191017600c9061144604e4360902f030614f4103876500ba3bfc70b86d91ff6202c34e4139827200620b6c16d1a8d053690386da8273149c3608381067204e415b80c3029a14d40e2833f055905363608139056e186c06189c508dd04e64e286c10cda418430d825f06560c8c142832d144607240a6818b0db21b8435081391dfa36fc205418b818616542e386a10ae9053612f832d06460cac30d8a230392053416186a11dfa36fc0a18d32829b097c191832b0c36288c360813922d2071c3704139856a1b6406185951c6d044635d847e811f07e41a78377067901fe0c5850109da1494733405f80fe017c0478111082204b42318f4e8223037c703805d0dc20c541858311027a05347af811a811f1b8c18a830b062204f4107407f8b8a030c02f86150222083429e840302661b449178ff300261b5409c808f0dea174c8708ded00fe0842047c6d10daa017c0c9834d203e48f414f83770446082405780b103aa082c07b81d7035e06642ee8ad9011e233a0c9c6d500be037c08f802f23b608546f680b1048d04e602f80df17ea0dd409c8719069e064c23991db042908362e185c50daa1b44061813d04ba1b2417390ed042e0834212421786ea037c08b834d1b820af488782231bda085c05884eb21e5097609e820f047a054445884ff1d42100c301413d8206297451a8150822304f418a830b06221b5c107810314ba0442107c11b08fa13fc311413d8c2a171410783771bda40ac04e813d0e3e093e304821182860394635413d8c2a083c1bb902b1bda027436e805f0b7a171406f813d21ce08448ed8ded042904f630a820f06ee40ac088825d1ca618541078ded0b8a0ddc815811104ba046c0e4860900921b7429082b90006476c751824f0c4a04f46e584e709b213ac19b425d9d420ff42b2424f8b7a170c31591b31c4a0bbc376811b092a0ccc07885d11e75044621281108497249405189b0841f017c06185c501be14f403983fd092e0a041a78fe5073e0de4057820713fa055c125802f041e003c2f442078a42081a125cccd048f082c114c0f7140206bc10ec8b90c22228a108c2111fe60ddc6f6903f21ce401c04e860908e60c9c7e6869309ba175484e82158c12050c0ea421181421bd2107c1110206083611e8f5f03ed044606f8151146a016c08b406380c6278a087c111021d08063fe8e9e825704ac51f403f93d600fa0facffb0031053e02791411dba053a0f8c18102d221420ecc73f003105866718161185105b64e98c1880b3016485c4147870638441148a51058a051a01cc039045d04b620981f113c503be1d489e2819712f43704091a35e46d203fc12d10921b3a03ed159221501ee430800d8032140c03e800d0b721b5436b8f430e121984352843b0a6900fe32588d4801b003403e807f03da01ec00c85032022072480a8247030627f4007809d0122032c7a186990da607641e089e3241a138c0b9820d0c5a083c0c788c304ea22e4108803e81970064808853d0b6219944f1800f013a032c066820e80fb01fc0f6807b0032140c006871f202207240fa9015048e060c29e807d0cea1b8c37086990f0e16941e080ef0cca1e944fe800f13c6483413384e304b6476c7bc40ef803201f480881f5209e19ac13f807b0032140c701832706464094006807d0cea060c80a86e10b4a07b4123871f039207d413091db1cce047c7bc407d8032140c29c84dd0a7a07d42df85b90cc2140c03e407f83da0064912846700fe436203ecf431c061a441938700801b0064405807b0032140c0b682010026003480891e70da61b5c7ea871f03920a5c0c1807102a201f40778e01241908060b6807b0032072418b41ed901600620f5c64b11f6021451c40ef81de0274428806307e630b45e98bf705a60eea077c09d023603bc10a8c4282db00340d4816d00320724234826482db1a6c3cb86610dc501f608d809d10a205444aa80ef042a310203dc07b02da17cc2f590670b7201f4006416d80f617cc2f581eb00fa006403d816d0336473440f41eb8032140c03d86610b721a947bf829883371c7c00c407ba04a01ec808839b049d01ee13e826b204a07d403d91e71e9a44a4138832506460c9c3348f9708ce155c0cd8e4280f728ec81281eb1c06140c10e807b0d32080403e8e4283d7087413e807b0d32155c0fa82010cd24094135832506460d4c381819b1c8609fc12581ed08d207ac0c183d88337066c13f407b83ea080433490251e8648b4721830d00f5087612e90250a06134451d821c84bb07d48128e03207a0c9c2ea84dd043a07d4701832704b9080613e826b204a07d42df86670b72155c51d827f04023d5428185b70ba909f6348829909a61c12100c27f0402175426e821c84d709ac00c42718b7216fc0fa863b22521a441938a8284d707d433585b90b7e140c7a18e030d220c9c2ab825d8baa096626e8538849f096416f41f5803214f432b90250032119c808846903ea0854281879704ba1a641e0904f049e196c32f826703063afa133d1e90195085610a88be84cb01c40fb425d8cae3d0c00c425989a20872127c6990ec5092e2dc86c70c3a07b42d442478d361e5c1d7922f098214f2122c3c509620f0a121c5210031)))) (q (q (ReplayFast.packedGroup 6 0xc863868018863b437c00c431b87020062187c5c900310c362b280188613169c00c43078bca0062182cfe100310c0e7e88018818b031400c40138026006212ac25500310bfe871801885fb436400c42ed9ebe006216ecccd00310b667df8018857b3f3400c42af9fe20062156cfe700310aae7908018854f39d400c42979cfa0062141c60d0031096e37f801884a7131400c42038a4600620e5c5250031071e2338018837f14e400c418d8a6a00620c1c5010031058e69290a31809053e75080188267166470782c504b504a60e58018823b152c1e34107a02a0062081c01909be135c29c40f783720422075c0eb0c09027e0d8809e81d715bc2bb86de813f027c075896e813f027c16c81be81bf104415340bb80323f4c02b85bb1d1a2142046ce1d226d00be02b8851036200bc00c8057008601ac428808d13fa40ec05d810300e228d409e8c2f17ee02260948283020d00be00c8505030604cc00c8fbf0112086413b805710a23f44017903b00d602ec1a88103030e037c1cb80d709be0aac75b818d023a03dc16e815081ef14f481d810301ee02c47e88161080a48bc51a82ae8267015c08f4089946a022206fc0b1015e03dc0b180df029e30a2044c06b05020ddc00c8fd11f7e00bc282903b06a2061c815861501ae263c90a9187038e137c15580888177006405d813310a102ee52e853d02060d4405d83a106ee02bc030801a8177018c2318011146a0234282806106a2080c7e981430c12440c05d8c9484070564008810302a240ec24b816102e306c407b408d803204cc046905320f237cc29e9051242a05c2046c0191f7e3f4402b8fd320060234039820300aa41b41ea801a81830114060829683932a843958acc83272fd479382ec822b477c1ed405b834a0c2c1ba8f5f069a1a8c1488dc104a60ab408a805b0dc60af4363868f215a3e040c990ed1bda13ac0e490f2854b0a9408f42fb802201c212bc1f90ad6095a0c9cef103250bde035807285eb38c425c42f1a0760062177c65b08dd0bae0dc81c311c902e62ca80190b8e3f2c01280b885d304240d7810e85cf083c6c3428b8b220a2a172cd5d1832083c6b94101820234a2170c7fb0f0d02e622380b91d9905760e8815c82431c6c24980098a96048400483da82bb32f40ae8cde85bf060c00c42db984e08446bf42d98e56265216bce0f0f0e3afc5fe8de883e30c340f842d59b3e35fc10a8c2685a3309c165cd652146367a161cc271aca083c6bf42c1842e3592090c54d077a1072084c1091186178409042bf9b4a07446cb42b79ada365c10b8c2e856b1b2429f42ad860e1a8c8de40cb89a2134c06542a98a0a0062152c06b1fe50a8e28090de853710cc2494101980a083c69240759a6234941068d288023004403584691fe601d4428401188d2040400881c300ae2142080c469002211a408040158bda005214cc52121250a5e64c829598ea12ac644429381260a2642881c313ad09ce049807084df1ef44eb4269990a32241068c9283ff09b40138f7883c331a462d820d18bd036600789fc806700cc21c8e7a812b036404a409783fe07e404b40ef81de2a92098c0d3024703345e940d1913606da049c2631fe6275c139826f04d206f41c9838d00ae024c0da88c3114614947f3838301a218fc45381a713fa22e409182d705aa04c40f08289114a0edc1f785f50c3a18aa139c9d700ae09cc0de88b481df03bc54c428f80323a842908e4f1c710a362318018847f1dbc11f40fb81f60062056c5211c3d015605780ad00aa0312145c04705a61ad2141c95f0e46257213ec723125d09ee6688d450956354a08fc1b110a101ae00c853d04fa01ac45781b910a2438c13d9159236e3d7c1bc901f023e11a418a8f7884fb01ac45781af124901ae081827b00d60064099885d036224fa035c019020601ac13ac85103622492082c1b90362224a035c50500d60412138c34f17e909b618a807c84d71d940c142678306134c3b28fc9033d0996290853d0a720ffc893407d80ae01f413281b5836a2222132c07d00ae06bc04a41d78a42075a12fcfc518b506d60da88a884bb096c8f44259805a0f0c27f91b083af12ec269818282eb135412c40d9836a06bc454409592ca06f444a407d8032036404a807d037a0c4c46b409583ae05cc00c8f210a4a442c0d38383012a202c142409582e6006429281a71e42075c885870d1cf605d41898094836f276c13689aa82eb075c0b980191e4205d4292910b0e1a39ec0d3838323d2202c0d383831d7239440db8cad210e31520ebc173003214940d3838322b23c8203ec173003214940d383831e4201f4142825d22b200640b98f210a4a069c1c1807d0e3e0a7475c910b0e1a394473d8095132e097c30482651a7e192c0eb4265837a192c427425f8c12050c629425d82e63ae412e89de80fb202c03e425d80320a740b98525034e0e0c790807d003205cc29281a707063c840ba870d00d2202c73d8285012a102c12e88a8812b0cb4191809484bb069c1c183411ca232b40c78c54848f0f841da423f87c20f4a111c45f13c5085e1f889e2842b0fb44f1421187d6278a107c3e713c508361f289e284170f3c4f14209879a278a0e8c3f513c504ae2fd812a82cf0c0c11f415b82ce056a0e4c65d03a1071e0fc8a5682ef3e9c0bb419580ba0652035c23700d5) (q (ReplayFast.packedGroup 6 0x32e1a18d6c816f06a40058f1d05ee03640e388e71532021c07e81e080f706040168f788033166c12e400b81260b7c12182bd022a006409f81ed001602dc1ed8ee30aa6152c065831300f502de08a8019048607b415e813b01ae0ccc05b806b0129002e0d48243057a035c19981ed0016199c05b4115803204ec12180d702e60bdc04a401983da00640bf81ed0626090c06b82bd03ae09ac0bc86c50229075622681a8832f086c0cb41d193e2116450041c3844621da097c5870b5e1ffc02341218372070c473411d95562ab42ef8a26822306c40dc882f13e6224a044c127011100260638111001208446c840098012031c16d8d768223002406382db1839031e00482d500120b0c0638c2680970af402581be818f3c7c0638c6a817b075412881e6801300241d382d11db616641628e1503aa0b7c15481830bd100260048d9f022202f4004812f17563b6c70a8003023a4812088c0091ade16647ce8cd51db612a47078d0b017a060c0978bab0242071c08887fb1b56171c1458d708223090c0888419084e35d2090c1d1024102f6004812f02422eac0338d6f0b320b1464380bd03a30b046b040bd88de199c05e8d2680cf1d2c1218067048a001400183db0a8a152c1e08491042504be5dd8b830ae61eaa090c009182230c42b985990242430c1e241218ae62bc45d58edb1c2a000c1e3811d815a10cc0a740098012309a00bc017023a168c3c3806707b6000c122411d830610cc170400980120b2a033c1210e7900260e88d9100121d2c2bf8439192a02cc635400983a236445d68bab0486019c0d1847909da10cc00483c5000a000c2a240678e72383c68b806718d6090c2548bad1756060c21984ed0ff612cc6d58ce105a6011c3b68751025e02cc65f8c95006e047416242cb8b560b2a071c47901c50c066cb8c2f0422361a179c1a303063e9a145c67305150b9e23a897485cb1094318422b82023e7465540138af615dc009822b0c11095e7078256859f30bc6d290a31ad908066c082011acd06b66b682e7185d042608781ad02110a766988c05042a34a2076c0ed1a89058e0b18d30852b06e40e188ca84e3091c0a7874a848f38e41e084e50786152c861812c83f70b940fd8c0f20fe3052100c20f1851078e07581bd80ae063e45781bd13ad03ae075820103520c542cb8207001e166c2ca80ff0546375c01a8fd304e227f40c7804f10a601ba0c7c24b052903ae10081a9062a165c103818f061e003c2cd85950aa211bc12381e31bda0ddc87380ea83c706a423782a300ae0a04057827103c627f2123c2a3030606040bf805702ea27f422484b5006a3f4c13881e383c624bc358891e83c703d412581af192e078c45a418f840206a418a818f048d09960c1831d0129091e0e081e59e1a06020c7c02d04da3de478688468097060c1e0403585020a7c1bb8de2801f165c6c2800f185a06a41078d6b1e3e031c636400f8b2e166c68e807104da003c01a82f3097e0d044e7403580e209b46a9816f03fe330c7bc8c6d054e063c0158d01054200d4459400f8b2e01c41368d530b2a06a41928d850b3634740258db10402160c007824702de013c0ff8cc31ef23dac636818f005635ac68088b91f1a22d430881e4848f01c42cb826d0b36347417983411399085e06c80948403199c0d441fb85ca084410b8d5a836b031c6214141830606fa076cd4b041a350a046c08d035103560c182de814b33f46a78f771981023616f818308dd00a648581af1305008601480210351014e140822103f501462ab8619014900a6121804f00a6067c26981be804309b40108069004e00a4897805118b202d46eb8c8280a309b4010802902f644bc01382a700d215b4015815900a2380425b8771011a035407681411a2a229c1678da28283063c63440ed9eee0e2c0de81b481ab330c65482cf01a902361538c4b194e33a40c78d01059e229a028c02b19e600a465a82a1004e00d40c78c5e806b09b4014912f004e0a9c01581b5114a0d3415d832b200d008603783ff081203b46be80511ab60564136816f1a8a01bc2af8cb500460084686858b006a3e3467991370fb61f7c3d18791048e121c6c18f8b053a0c041c88d86806b157c046402182de01bc0a0826d1a8a32d42af813b0f6a44f487b85830a9600d4679808d004100d61368e27006a37b404a40ed84ca01ba028c24300a2053c4e08f6a80a300b4028858104aa0802028c3fb19e60fec1368d4507f600b40ac80ed196a05bc0cf8cd7038a10147b580670f3a014462f8d8306763432076c02d04da03b47bc840503510d164dc8025135107a639d876b03d10d0688682cd059e33920e4c34103910d0e1068da486831cc43918aa2867f11e419a433b803a429a012c571004a1b7219cc57d0dc5099e1338d5d1ab6427c6b1426784ce35cc1068d8e84cf41fc2528d7c8033099c00c405b80b60062132c2650031075e0eb8018866f172c00c426b84d600620cfc19f0031096612c8018866b3cf400c40ad815a006214cc29900310a8e151801880ab015400c405f80be006209ec13d003101fe03f801886671b0c00c417582ea0062103c2070031091612280188427084c00c4227844e00620d0c1a1003106560ca80188403080400c41c5838a0062061c0c30031026e04d80188143028400c40d781ae0062192c4470031) (ReplayFast.packedGroup 6 0x249405181af0e2e238a013cff30052018406c8005004e01a41468035069e0a0405080e5013a1824041403580c200a40698ff301b209b4002829f22a209dc0578229049602c464b402781b6060c18e800501c2036c06980270fde00a40308f1d01b2375c01a807b04d208a406480cb1b1501ee03080e104da0ce201ac00501a61fbc01480611e3a03847f980d904da09dc23580b5005a0ef47d1857d1ed601ec79391df01e23d4a013c0e70052018407080db1e3a060c06c8035063a375c05a8269004e460c075859d04960ddc04b8260806b018401683c71cc610cc04682a300c23fcc0168f2701c2034c13680051bae029413b80eb0b3a00d2052c0611bae00a406c826d071600140ac80b104961b8c24d80ef04520292077c0b104523272073c0e101b6060c030802901a609b418e8dd7046a06fc38c80ef09b606ac4e380e70326013c0b7810b066a398c78c40ef865a0c9c80340eb80c209b437040e19fe601841368029080200940758f6c81b7001423740b584d202d40f040d39fe600a403080d904da0014129830f04b6041c81c85b50ce21bcc0c1834f08de0274002860900d210141409229046e0ba40728c7118c23174626868d1f71020e1748c6a80c30c540418061005204ea046c1831f46034c10f4083862a0382030c061000a0c547f98025030205fc02f81e30b8d020609b8e2a80c301841fe81a880c31664014922103bd00a6002808d01f600a418a80ee805307d400280d5008600a4029c09d049d00a607e810100d209b401083cb05be134c0cf813502aa43840fa816f027e06a400286e31fe613bc3418263089a05d402e804300c20d3c6f68e77200e02bc24b80810656014c04182bb137e092c50180db068e1d3440281910df600a43208633193903264da80c90e461c1a080c005011903f618a80fc81ff0fdc09440fd81aa05fc0c080050352017c23740f9843a242a077cff30352001423780ff01c3060402f817e81a7034c0d18313202e0ca440d84050319034e194810d062601ea045c0d3121e022c0d789868117022c1768ad08117034c48781af0372261c428823d03360de4151900714f62b64564834f01162912069c4a901b2029c42881b1130d03360dc81b1112901b60f6800d031601b2042c1ed001a00140a7833310a2091c0ea806d010a01c405b4085801a001470a87711f3a0b9a036c1ed001a001403881fa80d73b6c78e87871d7e2ff40ad897502ba02aa033c00d035101460cc811a8093182407b8c6a803f0dd46e1401d801a11ba008c06101be2ff466990a319bd0036008800d000a006e0318850801b0034053801a801b004400280710019005645c808713f5003600a806b003608ec0e38c2f003e0074070812b0e4e003400cc0190c960214480401d803e004400a8665001201ac00281c710a2007470d8c0f08520baa00ec015040a007c00886650012199c612855b0cbe30a42c2862f17f60074719401f802a197c6148aed00d6199400d81cb031200140e3885117a617a404e8221043209e4112882d17be007c0f7819d1e69007e5ff8241052900663258a3c802b012400288510022006400a8e0f14a215fc0288c79052900560088005038e005400d81cb057a007c06f829d1f4e04c200cc0150092006c0e58005038e004415e801900ce007e4cc84e5003d019e02480150032006c0e582bd05be071c00880df053a30bc179817717a60e4c0704019803600140818189038e004402880670cd601c4149801880a3006c0e580111caa486477f40158036072c02481c7002206fc0ba81a31c7201b406682070b2e19840e3801105de006c0e585bf00a20052066c01b00223e747c782aa802b001403891c3020200548f4406d8022071c00d81cb037e068c71c8049000a3b6c03882930201012600d837907420c9c02481c7081e027417f80c500e600144288011019a0bbc717904d00da46dc8ac81171e5e048c11540cd80360de41d083270092071c20782ff0022001404e81cb037e134c11380cd02623012066c06d04b2051c00fc075019a078200dc005038e2144008801b01de01ac00f82a501a6018c038837701f207e41a78257045a037a07cc09d01f1034e07782a50036007c0e3866100220bbc08a800510a2018c06980fc822b209c218809c81fb074c07cc50917a5014612181c700220bbc09985bf0b72470c028401b815e001400880ef00d601c400d40ef81de0014745885081df001408f40d3800a0bea05bc05904e204b201cc0d1007209ba055ce0f17fa30a45fd8bff184a2fdc61685610c7204ba00cc16320f60402005c1c9158900160f68004800f09fc8f48c50800b002c4fe81a9016e071c0698f2f000a38e417680030156199c3308e1b1e3e08bc0038f31030a15cc0058edb003203bc0f8815681df05f436a80448033199c32d8173003203bc48e91e881df06948f4837d01f1034e07e80d304da045413981a9016e199c0e38d3b1a420e440bc848501de34920bcc00b01b202541768aa481a7034c00581a9016e3b6c3338123020103f600581a9016e3b6c33380d9038e03f4049810081a706a400580b70cce3b6c03080d3020105ce3338ff2822b09b417b40b7801602dc08a813b8dc21b8c3c381e501bd045600580d9062a063a05bc26d0352071c37180b7005a403a05bc00b1e3a03b405b83911b0e))) (q (ReplayFast.packedGroup 6 0x740044021801a006c003807501ae07f40ec89fd0c120074635810f024e311a00ec64b0015006e006807506ea0c6c06b802705fe0a8c176819b047a0e7c03389fd03ee0d3c2aa80490256006401f864b03d60514562400780ea006c0b48027000d006e0068027084a035c09c805b1ca500360168021001a06a40338023003a01d401381cb09a2136c0178303027a01cc7ec81610006006c2e6840507aa0304369849c805b003403a81b90362072c44a402180ce003403a80270396080c0b88377009a00840064023801a072c03a80cd001a0c241bb82031022138426f830306a228d481983a11f6e3b5a010c02f1c090076121800d00ea072c3ee401b84860ffc78e400d8486003406c8042801b00340e58e8c801b072c41e4009824e339a002c1ed010a00140364007a322033a002c0031c721e8437140038012000c002804f025900160028027000600240278033000a003401081cb028211ba002c005000e006c00e8307103d007600d800705fe013200dc0030012013c06f800d00360b6421c82ae8037000c004804f006a037c00e8039001a00dc1218022800f000c004804f01be00140068007003611bc06f80350072476c06f8035005a00e60e58036805b037c2198035005a00347338039015a008a01cc0df08720aa43f8403381be003400e8439008200e200dc2d91fa610e48e240078006002402780df001a00cc14483110616466402b829d003a10dc151801b05aa02fc7339165000e19240a94057800600240278289062200141bb830b006a00b40068249073205d419e805708dd00e606f8437001a00e414e405781d201fc33c867d0db1001600280af05460072002c04f00ae003442880030012009c0024057801a000c004815900ae0bfc03880df00b2086c15481a3030610f408882d480b3015c001800902b201c4185800d055e037c17f800d08720b640ac81bf0406090c184822902a2058202bc15900e2003400180090009006e21b89bc800b0a14068829c80070164002800d00ae0024038801b000601940318317033206542d682ce80cb0a14068816280c715fc16b40038036016402b8009062201c4167807507ae3afc1ec87870a96000c0ee80628037016403880570afe002400d8311061601d417f919902a2001c75f878700c7018c055401b80ae001402c801b001a204c5fe83d708de0f643c3854b0872000c1e38113062e270c16e401b8afe006a02cc0570afe009c06c801b97fa0aac04a400580ae0024032805901b2009c002801b03060a5c04a40598012019402c805700d201ac75f857f00de10fc03381c3191901be33488770386364a035c05707b2000c3c3800900ca016436c83a51e1a01aa034c009016e019678e805780ca06a200dc46f016d0026004802700ae00140d4826508dd002603886d500ce06a423780b9064a006c4288063185a002403490c50401002661680b9064a11bc21b80088037006c617406581aa0072025c0e3033d011e2c9823e802f0b2400b4007802e001c0388017802e0c0415b8047057e30ba023c28f1db5005e5dc8ce700960b3c5db8c2f1b4a08546c380171b6e007421984370872383c0638c6f1a3e011c3b587610ace02cc6818c9b04aa02b42bf4017985e08546c38bb71772005a025c06f079606b4006804b13fa01940e68db6809715cc121804a80df01bc6c34075804e2142037c06f0006385a037c06f1b0e3cbc90284331e3e2ee47c78edb15f202b2037c00d08de06b4034c18305be3b6a032c4ab19cd018666b8bf7041e334a01bc18708720b74153835705360aca01ac239175100b65d38b8d042a2baa011c02300c216c441e802d0786060c0df8203006900b6016803705c9018601181a3055e06fc21b8203107a00d640f90251b7a027c6d6811d03663a2a011c02300d2024c428402381be013c0768023006a01c2027c26d00e1008e133806113fa01d40068065197a35f46b1820b0412008c67c80790ebe18a4133806101be01d40068285046e013c8c1824d0169013e6be8fb91a29008e6b1802301be150c0158d15050a0a1c8f8806f046e0884134804f03c201dc66f80dd059a07a203cc2a1039e0814143406580d2019403d807d19e601e46c3407d85f2037c015831e80f7037c03880d9041a037c0ff825f115d01e61c88f7680d30b2406f40659966083465a406181be009c0384041850a02ec1434009801230a46178633008101360668850808b0a34038404383960252005c1a9001600345638ac50e622a62005cac70016003456287231591004e1a6831106ea0a4436486cb056a053483e400b804e2144005810500ba0c6c129802710a2002c00680c505fe08c417190fb235e46dc225809b1fa6004c07b91910179002e006804305e2002a021c0a7001a015c4288ac501ae00bc1788351027a28d402183a1024a0ddc18480c9037602bc63b403582de001e00380350396019201ac0270053015c04a4021804e0252003c007004e008410b4007863a0aac02681cb034e0c8c1568eb9004e0014142807d004227f402b821b030601e40d4817b208a0ffc20480290d7a1b8c15c899d01ca001a014c027000a0a1413d8045071a06da010c02105be0f2c4e44027835200a403080d904da0014069802720860d4c0cd839f06ee08a40348035101e241a01ac035011501a607a893e806b) (q (ReplayFast.packedGroup 5 0xbb40cd91490206089c87d86851e7e015404c8013011e005401f80190c9607ac1dd800b01e50016006802701ae000418880070236000c190885103da002400781d91fa6182404e8015003a001200ac60901ee3112007c00d004e035c0008311000e003a009c00d004e000418880d7001f00c44284009801a009c06b80010622001c4288031001a009c000801105fe3bbc1bc9117000607b402e80d70622001c08d8851036a02c45f681b901f1001e006800100060a0c0038ead066e1b4c1fb8304800f003423c828303460004188800301ae009c02f84a1067e1b4c07f4001801a0af4000400581ee331a000c00d00121b843718005064207b403a80d7004e000402f802308ea3d3c06284a701be450c2d183df00ba06c4010400180ea05a40078001004e001c7be8eef05fd001e00486e300261a840138005001e001c0f68075018a07f405480150d3a094c0644013801a004c01380050642035c8ab800f000e002433a81ed00ea00040d5834d047a0cbc1988f7d01520a0411981fd1de6032400acc7518e6057c6414013804e00ac7ae82ff0023003406b80270099003e0068ded000e001419081ed01ae014a004c00500ea00240b48409035100260068005064207b403a80d7004e017c23a84a703a200241fe816c80130034002805f018a00242548321004601d401380d708ea129c8a1800b03da030c2de800103e604640b28bf10096476c00780111bda00540648c3a8023182400e814318d5003e006807522860314002832103da035c00780c91bda00745e9400f97b62f745ec82cd008d002600680050046017c03a802701ae11d4253914303da030c062800113fa02245fb800500be076c03a4007801a0762002c007001a035c17e8004800f0abc00681408003009c428800d000e1b2437080250dba12a416380d7004e0e2c0338009002601c42e3859b0b2a166400f830d001e046c1b6803b02d61bc438886b308ba0002004c00d000e1b2437080090296019c01286dd02920dd418d80d70642017c2de862b002e0a0c0c68197038a136414c80110ee20fe4354906300760ac4408800b05ea04542114017800e1b2437083fd040d00461a68dc10102107a004c067097e06841fe8344800f003418d802700ea006c003800903060c8417e818d002e01140e0803d00463c344fe8021024e2fdc0308edb00210086496827d12550026010806700110086006801b000e01d406b8027013a17a46f681671662024401e40098df2002200ac0870166228c00a88b5063222da004c00d0036001c03a80d70042008c3048009021231aa004c0090a11008e00680d7004e3f54028400993fa) (ReplayFast.packedGroup 1 0x1000600a413a4003800600040de4003814e21440908001801a009c06b800105f2000c185831103da0c8442880050022062417f80c506f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22487 : (runProg 6 (evenMask 217) (s22487,get4 s22487 0) p22487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h72 h80 h84 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u8 := (R (R (R (R (R Z4791 u20 20) u39 39) u72 72) u84 84) u103 103)
  have good : Claims4 f s22487 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3868,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z6817 u128 128),Z1854,Z1854⟩,Z2780⟩,⟨⟨Z244,Z5047,Z244,Z244⟩,⟨(R (R Z1250 u72 72) u84 84),Z5652,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u109 Z2122 109),(R Z7117 u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2942⟩,⟨⟨Z492,Z5163,Z492,Z492⟩,⟨(R (R Z1439 u20 20) u60 60),Z6056,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2357 109),(R (R Z7550 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3202⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5287 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1592 93),Z6548,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),(R (R Z7778 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4905 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1133,Z5443,Z1133,Z1133⟩,⟨Z1930,Z6861,Z1930,Z1930⟩,Z2828⟩,⟨⟨Z300,Z5072,Z300,Z300⟩,⟨Z1321,Z5723,Z1321,Z1321⟩,⟨(R Z2185 u108 108),Z7177,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z2987 124)⟩,⟨⟨Z511,(R (R Z5197 u20 20) u84 84),Z511,Z511⟩,⟨(R u29 Z1483 29),Z6128,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),(R (R Z7636 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3263⟩,⟨⟨Z750,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z750,Z750⟩,⟨(R (R Z1656 u80 80) u128 128),Z6612,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2614 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4933,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5484 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1971,Z6901,Z1971,Z1971⟩,Z2851⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5093,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1357,Z5785,Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R (R Z7274 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u124 Z3031 124)⟩,⟨⟨Z548,Z5228,Z548,Z548⟩,⟨(R u29 Z1501 29),Z6256,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),(R Z7684 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R u16 Z793 16),(R (R Z5345 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1759 u97 97),Z6668,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2666,Z3733⟩⟩,⟨⟨⟨Z141,Z4981,Z141,Z141⟩,⟨Z1200,(R (R Z5560 u39 39) u103 103),Z1200,Z1200⟩,⟨(R u8 Z2050 8),Z7004,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2878⟩,⟨⟨(R u65 Z440 65),Z5129,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,Z5984,Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R (R Z7378 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩,⟨⟨(R u16 Z570 16),Z5258,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨(R u49 Z2526 49),Z7743,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨Z936,(R (R Z5373 u20 20) u84 84),Z936,Z936⟩,⟨Z1818,Z6743,Z1818,Z1818⟩,Z2750,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R (R Z5399 u20 20) u84 84),Z1102,Z1102⟩,⟨Z1863,(R Z6828 u128 128),Z1863,Z1863⟩,Z2784⟩,⟨⟨(R u8 Z263 8),(R (R Z5057 u20 20) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1254,Z5662,Z1254,Z1254⟩,⟨(R Z2157 u44 44),(R (R Z7138 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z2968 u60 60)⟩,⟨⟨Z499,(R (R Z5167 u39 39) u103 103),Z499,Z499⟩,⟨Z1445,Z6072,Z1445,Z1445⟩,⟨(R u109 Z2361 109),(R (R Z7590 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5294,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1604,Z6564,Z1604,Z1604⟩,⟨(R u49 Z2578 49),(R Z7790 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4913 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5457,Z1140,Z1140⟩,⟨Z1943,(R (R Z6865 u44 44) u108 108),Z1943,Z1943⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z347 u72 72),(R (R Z5077 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1332,(R (R Z5727 u39 39) u103 103),Z1332,Z1332⟩,⟨Z2189,(R (R Z7220 u44 44) u108 108),Z2189,Z2189⟩,Z2997⟩,⟨⟨Z522,(R (R Z5203 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1488 93),(R (R Z6144 u44 44) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R (R Z7653 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3272⟩,⟨⟨(R Z774 u80 80),(R (R Z5328 u20 20) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1723,(R (R Z6632 u44 44) u108 108),Z1723,Z1723⟩,⟨Z2626,(R (R Z7824 u44 44) u108 108),Z2626,Z2626⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4939 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1177,(R (R Z5513 u39 39) u103 103),Z1177,Z1177⟩,⟨Z1975,Z6946,Z1975,Z1975⟩,Z2855⟩,⟨⟨(R u8 Z365 8),Z5101,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1363,(R (R Z5795 u39 39) u103 103),Z1363,Z1363⟩,⟨(R u45 Z2303 45),(R Z7291 u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3035 124)⟩,⟨⟨Z557,Z5238,Z557,Z557⟩,⟨(R u29 Z1508 29),Z6404,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7711 u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3339⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5353 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1763 u97 97),(R Z6697 u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2682 49),Z3759⟩⟩,⟨⟨⟨Z182,(R (R Z5004 u39 39) u103 103),Z182,Z182⟩,⟨(R u8 Z1209 8),Z5582,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2073,(R (R Z7016 u44 44) u108 108),Z2073,Z2073⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z452 65),Z5141,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z6000,Z1403,Z1403⟩,⟨(R u109 Z2325 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z577 16),Z5263,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1564 29),Z6476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R Z7751 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨(R Z962 u17 17),(R (R Z5377 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1824,Z6753,Z1824,Z1824⟩,Z2759,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1114,(R (R Z5410 u20 20) u84 84),Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z6843,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2796⟩,⟨⟨Z290,Z5062,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R Z7151 u128 128),Z2170,Z2170⟩,(R u124 Z2973 124)⟩,⟨⟨Z503,Z5176,Z503,Z503⟩,⟨(R u124 Z1452 124),Z6084,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2365 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3216⟩,⟨⟨Z696,Z5308,Z696,Z696⟩,⟨(R u16 Z1625 16),Z6580,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2590 49),(R (R Z7798 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4919,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1145,Z5463,Z1145,Z1145⟩,⟨Z1950,Z6869,Z1950,Z1950⟩,Z2841⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5081 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1345,Z5733,Z1345,Z1345⟩,⟨Z2229,(R (R Z7241 u44 44) u108 108),Z2229,Z2229⟩,Z3018⟩,⟨⟨Z539,Z5213,Z539,Z539⟩,⟨(R u93 Z1493 93),(R Z6166 u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u16 Z2455 16),(R (R Z7667 u44 44) u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3279⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R Z1733 u33 33),(R (R Z6641 u44 44) u108 108),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R Z2651 u20 20),(R (R Z7828 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1184,Z5526,Z1184,Z1184⟩,⟨Z2042,(R (R Z6975 u44 44) u108 108),Z2042,Z2042⟩,Z2864⟩,⟨⟨(R u8 Z369 8),Z5116,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1370,(R (R Z5822 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R (R Z7346 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z561,Z5246,Z561,Z561⟩,⟨(R u93 Z1529 93),Z6420,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2511 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨Z926,(R (R Z5358 u20 20) u84 84),Z926,Z926⟩,⟨(R (R Z1788 u33 33) u39 39),Z6723,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2719 113),Z3763⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z5014,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u8 Z1217 8),Z5606,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7022,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R Z2892 u128 128)⟩,⟨⟨Z472,Z5147,Z472,Z472⟩,⟨Z1409,Z6012,Z1409,Z1409⟩,⟨(R u45 Z2330 45),(R (R Z7524 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩,⟨⟨Z594,Z5271,Z594,Z594⟩,⟨(R u29 Z1568 29),Z6500,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z7760,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1831,Z6766,Z1831,Z1831⟩,Z2769,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,(R (R Z5417 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u109 Z1905 109),(R (R Z6856 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2817⟩,⟨⟨(R Z295 u72 72),Z5067,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,(R (R Z7156 u44 44) u108 108),Z2180,Z2180⟩,(R u124 Z2983 124)⟩,⟨⟨Z507,Z5188,Z507,Z507⟩,⟨(R u29 Z1468 29),(R Z6100 u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),(R (R Z7614 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z720 u80 80),(R (R Z5314 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1643,Z6596,Z1643,Z1643⟩,⟨(R u113 Z2604 113),Z7805,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,Z5474,Z1154,Z1154⟩,⟨Z1963,Z6892,Z1963,Z1963⟩,Z2845⟩,⟨⟨(R u8 Z357 8),(R (R Z5087 u20 20) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1353,(R (R Z5753 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R Z7265 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 Z3026 124)⟩,⟨⟨Z544,Z5221,Z544,Z544⟩,⟨(R u93 Z1497 93),Z6200,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z7671 u44 44) u108 108),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3318⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z5341 u20 20) u84 84),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1749,(R (R (R Z6652 u44 44) u108 108) u128 128),Z1749,Z1749⟩,(R u124 Z2659 124),Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4962,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1196,Z5540,Z1196,Z1196⟩,⟨(R u8 Z2046 8),(R (R Z6985 u44 44) u108 108),(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2870⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5123,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1385,(R (R Z5837 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z7369 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩,⟨⟨Z565,(R (R Z5250 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1533 93),Z6436,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z7733,Z2522,Z2522⟩,Z3463⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z5368 u20 20) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6732,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2736,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5034 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1231,(R (R Z5630 u39 39) u103 103),Z1231,Z1231⟩,⟨(R u109 Z2110 109),(R (R Z7100 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z486,(R (R Z5157 u39 39) u103 103),Z486,Z486⟩,⟨Z1413,(R Z6026 u128 128),Z1413,Z1413⟩,⟨(R u45 Z2334 45),(R (R Z7546 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3180⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5281,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1582 93),Z6524,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z7773,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3531⟩,⟨⟨(R u93 Z1070 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6778 u128 128),Z1847,Z1847⟩,Z2775,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u81 81),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1856,Z6821,Z1856,Z1856⟩,Z2781⟩,⟨⟨Z247,Z5052,Z247,Z247⟩,⟨(R Z1251 u72 72),Z5654,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2133 u97 97),(R (R Z7121 u44 44) u108 108),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2946⟩,⟨⟨Z496,Z5164,Z496,Z496⟩,⟨Z1440,Z6060,Z1440,Z1440⟩,⟨(R u109 Z2358 109),(R (R (R Z7551 u44 44) u108 108) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3203⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5288 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z6552,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R (R Z7779 u44 44) u108 108),Z2575,Z2575⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4908,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1134,Z5445,Z1134,Z1134⟩,⟨Z1936,(R Z6862 u128 128),Z1936,Z1936⟩,Z2831⟩,⟨⟨(R u8 Z308 8),(R (R Z5074 u20 20) u84 84),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1322,Z5724,Z1322,Z1322⟩,⟨(R Z2186 u108 108),(R (R Z7181 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z2988 124)⟩,⟨⟨Z512,(R (R Z5199 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1484 93),Z6132,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z7642 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3266⟩,⟨⟨(R Z771 u80 80),(R (R Z5322 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6616,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2615 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4935,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1169,(R (R Z5486 u39 39) u103 103),Z1169,Z1169⟩,⟨Z1972,(R (R Z6910 u44 44) u108 108),Z1972,Z1972⟩,Z2852⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z5094 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1358,(R (R Z5789 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2241,(R (R Z7276 u44 44) u108 108),Z2241,Z2241⟩,(R u124 Z3032 124)⟩,⟨⟨Z551,Z5231,Z551,Z551⟩,⟨(R u29 Z1504 29),Z6260,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2492 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3326⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z5347 u20 20) u84 84),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R Z1760 u97 97),Z6676,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u124 Z2668 124),Z3735⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4982,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1201,(R (R Z5562 u39 39) u103 103),Z1201,Z1201⟩,⟨Z2067,(R Z7008 u128 128),Z2067,Z2067⟩,Z2879⟩,⟨⟨(R u65 Z441 65),(R (R Z5130 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,Z5988,Z1396,Z1396⟩,⟨(R u109 Z2322 109),(R (R Z7379 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩,⟨⟨(R u16 Z571 16),Z5259,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1554 29),Z6464,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1819,Z6744,Z1819,Z1819⟩,Z2754,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R (R Z5401 u20 20) u84 84),Z1107,Z1107⟩,⟨(R Z1865 u108 108),(R (R Z6832 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2785⟩,⟨⟨Z267,Z5058,Z267,Z267⟩,⟨(R u29 Z1255 29),Z5666,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),(R Z7144 u128 128),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z2969 u60 60)⟩,⟨⟨Z500,(R (R Z5168 u39 39) u103 103),Z500,Z500⟩,⟨(R u124 Z1446 124),(R (R Z6074 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2362 109),Z7592,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5296,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6572,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R Z7793 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4914,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1142,Z5459,Z1142,Z1142⟩,⟨Z1946,(R (R Z6866 u44 44) u108 108),Z1946,Z1946⟩,(R Z2838 u103 103)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5078 u20 20) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,(R (R Z5728 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2209,(R (R Z7231 u44 44) u108 108),Z2209,Z2209⟩,Z2999⟩,⟨⟨Z530,(R (R Z5204 u20 20) u84 84),Z530,Z530⟩,⟨(R u93 Z1489 93),Z6148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z7659 u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3273⟩,⟨⟨Z776,(R (R Z5329 u20 20) u84 84),Z776,Z776⟩,⟨Z1727,(R (R Z6634 u44 44) u108 108),Z1727,Z1727⟩,⟨Z2628,(R (R Z7825 u44 44) u108 108),Z2628,Z2628⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4940 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1178,Z5521,Z1178,Z1178⟩,⟨Z1976,(R (R Z6952 u44 44) u108 108),Z1976,Z1976⟩,Z2856⟩,⟨⟨(R u8 Z366 8),Z5104,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1366,Z5800,Z1366,Z1366⟩,⟨(R u45 Z2306 45),(R (R Z7313 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3041⟩,⟨⟨Z558,(R (R Z5239 u39 39) u103 103),Z558,Z558⟩,⟨(R u29 Z1509 29),Z6408,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5354 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1765,Z6704,Z1765,Z1765⟩,(R u49 Z2687 49),Z3760⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5007,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1210,Z5599,Z1210,Z1210⟩,⟨(R Z2077 u103 103),(R (R Z7017 u44 44) u108 108),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R Z2888 u128 128)⟩,⟨⟨Z455,Z5143,Z455,Z455⟩,⟨Z1406,(R (R Z6002 u44 44) u108 108),Z1406,Z1406⟩,⟨(R u109 Z2326 109),(R (R Z7505 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z579,Z5264,Z579,Z579⟩,⟨(R u29 Z1565 29),Z6480,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),(R (R Z7752 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3500⟩,⟨⟨Z979,(R (R Z5378 u20 20) u84 84),Z979,Z979⟩,⟨Z1825,(R (R Z6757 u44 44) u108 108),Z1825,Z1825⟩,Z2762,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1117,(R (R Z5411 u20 20) u84 84),Z1117,Z1117⟩,⟨(R Z1869 u108 108),Z6848,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2805⟩,⟨⟨Z291,Z5064,Z291,Z291⟩,⟨(R u93 Z1286 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R (R Z7152 u44 44) u108 108),Z2171,Z2171⟩,(R u124 Z2975 124)⟩,⟨⟨Z504,Z5181,Z504,Z504⟩,⟨(R u124 Z1455 124),Z6088,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2381,(R Z7611 u128 128),Z2381,Z2381⟩,Z3234⟩,⟨⟨Z714,Z5309,Z714,Z714⟩,⟨(R u16 Z1626 16),Z6584,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2591 49),(R (R Z7799 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4920,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1146,Z5464,Z1146,Z1146⟩,⟨Z1951,(R Z6877 u128 128),Z1951,Z1951⟩,Z2842⟩,⟨⟨(R u8 Z354 8),(R (R Z5082 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1347,Z5734,Z1347,Z1347⟩,⟨Z2230,(R (R Z7250 u44 44) u108 108),Z2230,Z2230⟩,(R Z3022 u60 60)⟩,⟨⟨Z541,(R (R Z5214 u39 39) u103 103),Z541,Z541⟩,⟨(R u93 Z1494 93),Z6184,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2456 u44 44),(R (R Z7668 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3280⟩,⟨⟨(R u16 Z783 16),(R (R Z5335 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1735 u33 33),(R (R Z6644 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7829 u44 44) u108 108) u128 128),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4948 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R (R Z5534 u39 39) u103 103),Z1190,Z1190⟩,⟨(R u8 Z2043 8),Z6977,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2866⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5117,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1380,(R (R Z5827 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z7355 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z562,Z5247,Z562,Z562⟩,⟨(R u93 Z1530 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2512 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩,⟨⟨Z927,(R (R Z5359 u20 20) u84 84),Z927,Z927⟩,⟨(R Z1789 u33 33),(R (R Z6724 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2720 113),Z3765⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z5021 u39 39) u103 103),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u8 Z1221 8),Z5607,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7046 u44 44) u108 108),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z475,Z5148,Z475,Z475⟩,⟨Z1410,Z6016,Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R (R Z7532 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3169⟩,⟨⟨Z599,Z5275,Z599,Z599⟩,⟨(R u29 Z1569 29),(R (R Z6508 u44 44) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5383 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1834,Z6768,Z1834,Z1834⟩,Z2771,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,(R (R Z5423 u39 39) u103 103),Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z6857,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2818⟩,⟨⟨(R Z296 u72 72),Z5068,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1304 u81 81),Z5718,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2182,(R (R (R Z7157 u44 44) u108 108) u128 128),Z2182,Z2182⟩,(R u124 Z2984 124)⟩,⟨⟨Z508,(R (R Z5193 u20 20) u84 84),Z508,Z508⟩,⟨(R u29 Z1470 29),Z6108,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),(R (R Z7615 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z721 u80 80),(R (R Z5316 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1653 u80 80),(R Z6600 u128 128),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7811 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z4928,Z88,Z88⟩,⟨Z1155,Z5477,Z1155,Z1155⟩,⟨Z1966,(R (R Z6894 u44 44) u108 108),Z1966,Z1966⟩,Z2846⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5088,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1354,Z5760,Z1354,Z1354⟩,⟨(R Z2237 u108 108),(R Z7271 u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨Z545,Z5224,Z545,Z545⟩,⟨(R u93 Z1498 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z7672 u44 44) u108 108) u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3319⟩,⟨⟨(R u16 Z790 16),(R (R Z5342 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1750,Z6656,Z1750,Z1750⟩,Z2660,Z3718⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4966,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1197,Z5541,Z1197,Z1197⟩,⟨Z2047,(R (R Z6994 u44 44) u108 108),Z2047,Z2047⟩,Z2872⟩,⟨⟨(R u8 Z376 8),Z5125,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1386,Z5956,Z1386,Z1386⟩,⟨(R u109 Z2318 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u16 Z566 16),Z5254,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1534 93),Z6440,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R (R Z7734 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3464⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5369 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6735,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2742,Z3794⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5035 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1236,(R (R Z5631 u39 39) u103 103),Z1236,Z1236⟩,⟨(R u109 Z2115 109),Z7110,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z488,Z5158,Z488,Z488⟩,⟨Z1414,(R Z6028 u128 128),Z1414,Z1414⟩,⟨(R u45 Z2335 45),(R (R Z7547 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3181⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5283,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1583 93),Z6536,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R Z7775 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3533⟩,⟨⟨(R u93 Z1076 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R (R Z6799 u44 44) u108 108),Z1848,Z1848⟩,Z2776,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z1095,Z1095⟩,⟨Z1857,(R (R Z6822 u44 44) u108 108),Z1857,Z1857⟩,Z2782⟩,⟨⟨(R u8 Z261 8),Z5053,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5655 u39 39) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2136,(R (R Z7130 u44 44) u108 108),Z2136,Z2136⟩,Z2952⟩,⟨⟨Z497,(R (R Z5165 u39 39) u103 103),Z497,Z497⟩,⟨Z1442,Z6064,Z1442,Z1442⟩,⟨(R u109 Z2359 109),(R (R Z7571 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5290 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z6556,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),(R (R Z7780 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4910,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1135,Z5455,Z1135,Z1135⟩,⟨Z1937,(R (R Z6863 u44 44) u108 108),Z1937,Z1937⟩,(R Z2834 u103 103)⟩,⟨⟨Z340,(R (R Z5075 u20 20) u84 84),Z340,Z340⟩,⟨Z1327,(R (R Z5725 u39 39) u103 103),Z1327,Z1327⟩,⟨Z2187,(R Z7187 u128 128),Z2187,Z2187⟩,Z2990⟩,⟨⟨Z518,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z518,Z518⟩,⟨(R u93 Z1485 93),Z6136,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R Z7645 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3267⟩,⟨⟨(R Z772 u80 80),(R (R Z5323 u20 20) u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6620,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2616 113),(R (R (R Z7822 u44 44) u108 108) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4936,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,(R (R Z5487 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1973,Z6912,Z1973,Z1973⟩,Z2853⟩,⟨⟨(R u8 Z363 8),Z5098,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1359,(R (R Z5792 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z554,Z5233,Z554,Z554⟩,⟨(R u29 Z1505 29),(R (R Z6268 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2496 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3333⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5348 u20 20) u84 84),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1761 u97 97),Z6680,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u124 Z2671 124),Z3756⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4983 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u8 Z1204 8),(R (R Z5564 u39 39) u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2068,(R (R Z7009 u44 44) u108 108),Z2068,Z2068⟩,Z2882⟩,⟨⟨(R u65 Z446 65),Z5139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5992,Z1400,Z1400⟩,⟨(R u109 Z2323 109),(R (R Z7381 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z573,(R (R Z5260 u39 39) u103 103),Z573,Z573⟩,⟨(R u29 Z1556 29),(R (R Z6468 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R Z7749 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3493⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5375 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1821,Z6746,Z1821,Z1821⟩,Z2755,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5404 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z1866 u108 108),Z6840,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2786⟩,⟨⟨Z281,Z5059,Z281,Z281⟩,⟨(R u29 Z1260 29),Z5674,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2159 u44 44),(R (R Z7145 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z2970 u60 60)⟩,⟨⟨Z501,(R (R Z5170 u39 39) u103 103),Z501,Z501⟩,⟨(R u124 Z1449 124),(R (R Z6076 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2363 109),(R (R Z7598 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3209⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5297,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1623 16),(R (R Z6574 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2588 49),(R Z7795 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4916,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1143,Z5460,Z1143,Z1143⟩,⟨Z1947,(R (R Z6867 u44 44) u108 108),Z1947,Z1947⟩,(R Z2839 u103 103)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5079 u20 20) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,(R (R Z5730 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2211 u44 44),Z7234,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3012⟩,⟨⟨Z531,(R (R Z5206 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1490 93),Z6160,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R Z7660 u44 44) u108 108),Z2435,Z2435⟩,Z3274⟩,⟨⟨(R u16 Z778 16),(R (R Z5330 u20 20) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1729,(R (R Z6636 u44 44) u108 108),Z1729,Z1729⟩,⟨(R Z2649 u60 60),(R (R (R Z7826 u44 44) u108 108) u128 128),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4942 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1180,(R (R Z5524 u39 39) u103 103),Z1180,Z1180⟩,⟨Z2030,Z6966,Z2030,Z2030⟩,Z2858⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z5107 u39 39) u103 103),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1368,Z5816,Z1368,Z1368⟩,⟨(R u45 Z2310 45),Z7323,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3045⟩,⟨⟨Z559,Z5243,Z559,Z559⟩,⟨(R u93 Z1527 93),Z6412,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1773,(R Z6712 u128 128),Z1773,Z1773⟩,(R u113 Z2708 113),Z3761⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5008,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1211 8),(R (R Z5600 u39 39) u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7020 u44 44) u108 108),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2889⟩,⟨⟨Z459,Z5144,Z459,Z459⟩,⟨Z1407,(R (R Z6004 u44 44) u108 108),Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z7511 u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z582 16),Z5266,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1566 29),Z6484,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩,⟨⟨Z980,(R (R Z5380 u20 20) u84 84),Z980,Z980⟩,⟨Z1828,Z6760,Z1828,Z1828⟩,Z2764,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R (R Z5413 u20 20) u84 84),Z1119,Z1119⟩,⟨(R Z1870 u108 108),(R (R Z6849 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R Z2810 u39 39)⟩,⟨⟨Z293,(R (R Z5065 u39 39) u103 103),Z293,Z293⟩,⟨(R u93 Z1287 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2172,(R (R Z7153 u44 44) u108 108),Z2172,Z2172⟩,(R u124 Z2976 124)⟩,⟨⟨Z505,Z5182,Z505,Z505⟩,⟨(R u124 Z1458 124),Z6092,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2382,(R (R Z7612 u44 44) u108 108),Z2382,Z2382⟩,Z3235⟩,⟨⟨(R Z718 u80 80),Z5312,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1628,Z6588,Z1628,Z1628⟩,⟨(R u113 Z2602 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1147,(R (R Z5465 u39 39) u103 103),Z1147,Z1147⟩,⟨Z1961,(R Z6880 u128 128),Z1961,Z1961⟩,Z2843⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5084 u20 20) u84 84),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1348,Z5748,Z1348,Z1348⟩,⟨Z2232,(R (R Z7258 u44 44) u108 108),Z2232,Z2232⟩,(R Z3023 u60 60)⟩,⟨⟨Z542,Z5218,Z542,Z542⟩,⟨(R u93 Z1495 93),Z6188,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7669 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3284⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5338 u20 20) u84 84),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R Z1736 u33 33),(R (R Z6648 u44 44) u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R (R Z7831 u44 44) u108 108) u128 128),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4950 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5537,Z1193,Z1193⟩,⟨Z2044,Z6978,Z2044,Z2044⟩,Z2867⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5118,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1383,(R (R Z5833 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z7357,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3087 124)⟩,⟨⟨Z563,Z5248,Z563,Z563⟩,⟨(R u93 Z1531 93),Z6428,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7717 u44 44) u108 108) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨Z928,(R (R Z5363 u20 20) u84 84),Z928,Z928⟩,⟨Z1801,Z6726,Z1801,Z1801⟩,Z2731,Z3767⟩⟩,⟨⟨⟨Z194,Z5022,Z194,Z194⟩,⟨(R Z1223 u20 20),Z5610,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2082 u72 72),(R (R Z7061 u44 44) u108 108),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨Z478,(R (R Z5149 u39 39) u103 103),Z478,Z478⟩,⟨Z1411,Z6020,Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R Z7538 u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3173⟩,⟨⟨Z605,Z5278,Z605,Z605⟩,⟨(R u93 Z1580 93),Z6512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z7770,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨(R Z988 u81 81),(R (R Z5385 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1837,Z6770,Z1837,Z1837⟩,Z2773,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3889,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z5427,Z1131,Z1131⟩,⟨(R (R Z1920 u97 97) u103 103),Z6858,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2820⟩,⟨⟨(R Z297 u72 72),Z5069,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1307,Z5720,Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z7159,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z2985 124)⟩,⟨⟨Z509,(R (R Z5194 u20 20) u84 84),Z509,Z509⟩,⟨(R u29 Z1473 29),Z6120,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R (R Z7616 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z722,(R (R Z5317 u20 20) u84 84),Z722,Z722⟩,⟨(R Z1654 u128 128),(R (R Z6604 u44 44) u108 108),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2612 113),(R Z7816 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4929 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5479,Z1158,Z1158⟩,⟨Z1967,Z6896,Z1967,Z1967⟩,Z2847⟩,⟨⟨(R u8 Z359 8),Z5090,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1355,(R (R Z5767 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R (R Z7272 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨Z546,Z5226,Z546,Z546⟩,⟨(R u93 Z1499 93),Z6244,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R Z7677 u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3320⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5343 u20 20) u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1755,Z6660,Z1755,Z1755⟩,(R u124 Z2662 124),Z3719⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4971 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,(R (R Z5543 u39 39) u103 103),Z1198,Z1198⟩,⟨(R u8 Z2048 8),Z6996,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2873⟩,⟨⟨(R u1 Z408 1),Z5126,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z5964,Z1389,Z1389⟩,⟨(R u109 Z2319 109),(R Z7376 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩,⟨⟨Z567,Z5256,Z567,Z567⟩,⟨(R u93 Z1535 93),Z6444,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),(R (R Z7741 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5371 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6737,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2748,Z3795⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5038,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,Z5648,Z1242,Z1242⟩,⟨(R u109 Z2116 109),(R (R Z7111 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z489,Z5159,Z489,Z489⟩,⟨Z1419,Z6036,Z1419,Z1419⟩,⟨(R u45 Z2337 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3182⟩,⟨⟨(R Z615 u108 108),Z5284,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1590 93),Z6540,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z7776 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3536⟩,⟨⟨(R u93 Z1077 93),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z6809,Z1850,Z1850⟩,Z2777,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z5398 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1860,Z6824,Z1860,Z1860⟩,Z2783⟩,⟨⟨(R u8 Z262 8),Z5056,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5661,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2156,Z7132,Z2156,Z2156⟩,Z2965⟩,⟨⟨Z498,(R (R Z5166 u39 39) u103 103),Z498,Z498⟩,⟨(R u124 Z1443 124),Z6068,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2360 109),(R (R Z7581 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5291 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z6560,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4911,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R Z5456 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1940,(R (R Z6864 u44 44) u108 108),Z1940,Z1940⟩,(R Z2836 u103 103)⟩,⟨⟨Z343,(R (R Z5076 u20 20) u84 84),Z343,Z343⟩,⟨Z1330,(R (R Z5726 u39 39) u103 103),Z1330,Z1330⟩,⟨(R Z2188 u108 108),(R (R Z7208 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2991⟩,⟨⟨Z519,(R (R Z5201 u20 20) u84 84),Z519,Z519⟩,⟨(R u93 Z1486 93),Z6140,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z7647,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3268⟩,⟨⟨(R Z773 u80 80),(R (R Z5325 u20 20) u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R (R Z6630 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R (R Z7823 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4937 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1175,Z5504,Z1175,Z1175⟩,⟨Z1974,(R (R Z6925 u44 44) u108 108),Z1974,Z1974⟩,Z2854⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5100,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1360,(R (R Z5794 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u45 Z2302 45),(R Z7286 u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3034 124)⟩,⟨⟨Z556,Z5236,Z556,Z556⟩,⟨(R u29 Z1507 29),Z6272,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2499 49),(R (R Z7705 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3335⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5350 u20 20) u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R Z1762 u97 97),Z6696,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2677 u84 84),Z3758⟩⟩,⟨⟨⟨Z176,Z4987,Z176,Z176⟩,⟨Z1205,(R (R Z5565 u39 39) u103 103),Z1205,Z1205⟩,⟨Z2070,(R Z7015 u128 128),Z2070,Z2070⟩,Z2885⟩,⟨⟨(R u65 Z447 65),(R (R Z5140 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,Z5996,Z1402,Z1402⟩,⟨(R u109 Z2324 109),(R (R (R Z7382 u44 44) u108 108) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 Z576 16),Z5261,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1557 29),Z6472,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),(R (R Z7750 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3495⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5376 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1822,(R Z6747 u128 128),Z1822,Z1822⟩,Z2757,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3879,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1111,(R (R Z5408 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1867,(R (R Z6841 u44 44) u108 108),Z1867,Z1867⟩,Z2787⟩,⟨⟨Z282,Z5060,Z282,Z282⟩,⟨(R u29 Z1261 29),(R (R Z5682 u39 39) u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2161,Z7150,Z2161,Z2161⟩,(R Z2972 u60 60)⟩,⟨⟨Z502,(R (R Z5171 u39 39) u103 103),Z502,Z502⟩,⟨Z1451,Z6080,Z1451,Z1451⟩,⟨(R u109 Z2364 109),(R Z7604 u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3211⟩,⟨⟨(R u16 Z682 16),Z5303,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1624,(R (R Z6576 u44 44) u108 108),Z1624,Z1624⟩,⟨(R u49 Z2589 49),(R (R Z7797 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4917,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1144,Z5462,Z1144,Z1144⟩,⟨Z1948,(R (R (R Z6868 u44 44) u108 108) u128 128),Z1948,Z1948⟩,Z2840⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,(R (R Z5731 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2212 u44 44),Z7240,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3015⟩,⟨⟨Z536,(R (R Z5207 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1492 93),Z6164,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2451 16),(R Z7666 u128 128),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3278⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z5331 u20 20) u84 84),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1730,(R (R Z6640 u44 44) u108 108),Z1730,Z1730⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7827 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4943 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,Z5525,Z1181,Z1181⟩,⟨Z2041,Z6974,Z2041,Z2041⟩,Z2859⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5113,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1369,(R (R Z5819 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R (R Z7336 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3051⟩,⟨⟨Z560,Z5245,Z560,Z560⟩,⟨(R u93 Z1528 93),Z6416,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨(R Z908 u17 17),(R (R Z5357 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1774,Z6719,Z1774,Z1774⟩,(R u113 Z2714 113),Z3762⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5010,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u8 Z1215 8),Z5604,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R (R Z7021 u44 44) u108 108) u128 128),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R Z2890 u128 128)⟩,⟨⟨Z471,Z5146,Z471,Z471⟩,⟨Z1408,Z6008,Z1408,Z1408⟩,⟨Z2329,(R (R Z7515 u44 44) u108 108),Z2329,Z2329⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z593,Z5267,Z593,Z593⟩,⟨(R u29 Z1567 29),(R Z6489 u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z7754,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5381 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1830,(R Z6763 u128 128),Z1830,Z1830⟩,Z2768,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,(R (R Z5414 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u45 Z1879 45),(R Z6855 u128 128),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2815⟩,⟨⟨(R Z294 u72 72),Z5066,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,(R (R Z7154 u44 44) u108 108),Z2179,Z2179⟩,Z2979⟩,⟨⟨Z506,Z5183,Z506,Z506⟩,⟨(R Z1460 u84 84),(R Z6098 u128 128),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2383 45),(R (R Z7613 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3237⟩,⟨⟨(R Z719 u80 80),(R (R Z5313 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1637,Z6592,Z1637,Z1637⟩,⟨(R u113 Z2603 113),(R (R (R Z7802 u44 44) u108 108) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4924,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1148,(R (R Z5473 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1962,(R Z6882 u128 128),Z1962,Z1962⟩,Z2844⟩,⟨⟨(R u8 Z356 8),(R (R Z5086 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1349,Z5752,Z1349,Z1349⟩,⟨Z2235,(R Z7264 u128 128),Z2235,Z2235⟩,(R Z3024 u60 60)⟩,⟨⟨Z543,Z5220,Z543,Z543⟩,⟨(R u93 Z1496 93),Z6196,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7670 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,(R Z3287 u60 60)⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5339 u20 20) u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1737 u33 33),(R (R (R Z6650 u44 44) u108 108) u128 128),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R (R Z7832 u44 44) u108 108) u128 128),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4951 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,Z5538,Z1195,Z1195⟩,⟨(R u8 Z2045 8),(R Z6981 u128 128),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2869⟩,⟨⟨(R u8 Z372 8),(R (R Z5119 u39 39) u103 103),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1384,(R (R Z5834 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2316 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z564,Z5249,Z564,Z564⟩,⟨(R u93 Z1532 93),Z6432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7729 u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3462⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6727,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2734,Z3773⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5032 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,(R (R Z5628 u39 39) u103 103),Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z7064,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u113 Z2927 113)⟩,⟨⟨Z483,Z5150,Z483,Z483⟩,⟨Z1412,Z6024,Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R (R Z7539 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3179⟩,⟨⟨(R Z612 u80 80),Z5279,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),Z6520,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z7771,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3530⟩,⟨⟨(R u29 Z1044 29),(R (R Z5386 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z6772 u44 44) u108 108),Z1845,Z1845⟩,Z2774,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4904,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1132,Z5434,Z1132,Z1132⟩,⟨Z1924,Z6860,Z1924,Z1924⟩,Z2822⟩,⟨⟨(R Z299 u72 72),Z5071,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1309,Z5721,Z1309,Z1309⟩,⟨(R Z2184 u108 108),(R Z7169 u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z2986 124)⟩,⟨⟨Z510,(R (R Z5196 u20 20) u84 84),Z510,Z510⟩,⟨(R u29 Z1477 29),Z6124,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z7617 u44 44) u108 108) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u16 Z729 16),(R (R Z5318 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6608,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2613 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4932,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1161,Z5480,Z1161,Z1161⟩,⟨Z1969,Z6897,Z1969,Z1969⟩,Z2850⟩,⟨⟨(R u8 Z360 8),Z5092,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1356,Z5784,Z1356,Z1356⟩,⟨(R Z2239 u108 108),(R (R Z7273 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3030 124)⟩,⟨⟨Z547,(R (R Z5227 u39 39) u103 103),Z547,Z547⟩,⟨Z1500,Z6248,Z1500,Z1500⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z7678,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3323⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1756,Z6664,Z1756,Z1756⟩,(R u124 Z2665 124),Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4980,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,(R (R Z5551 u39 39) u103 103),Z1199,Z1199⟩,⟨(R u8 Z2049 8),(R (R Z7002 u44 44) u108 108),(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2876⟩,⟨⟨(R u65 Z434 65),Z5127,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5980,Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R (R Z7377 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z568,Z5257,Z568,Z568⟩,⟨(R u93 Z1536 93),Z6456,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),Z7742,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨(R Z934 u81 81),(R (R Z5372 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6741 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2749,Z3797⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5040,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5649,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z2121 109),Z7114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z491,Z5161,Z491,Z491⟩,⟨(R (R Z1437 u20 20) u60 60),Z6052,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2356 109),(R (R Z7549 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3183⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5286 u39 39) u103 103),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1591 93),(R (R Z6544 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩,⟨⟨(R u93 Z1082 93),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R (R Z6811 u44 44) u108 108),Z1851,Z1851⟩,Z2778,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22487 ok22487)
