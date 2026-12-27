import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19684 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 8855301941074556616748) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046897703) (lf 90169349013516) (lf 7046897703) (lf 7046897703)) (lf 1966289) (lf 3391773)) (node (node (lf 3020136461) (lf 8855401031261475225664) (lf 3020136461) (lf 3020136461)) (node (lf 62126769446959) (lf 16510484598) (lf 62126769446959) (lf 62126769446959)) (lf 1826971) (lf 3408241)) (node (node (lf 86321931657363) (lf 1107970730014720014) (lf 86321931657363) (lf 86321931657363)) (lf 9076653869361651925142) (lf 8389501035) (lf 116557896908816)) (node (node (lf 119307280507017) (lf 127553751547952) (lf 119307280507017) (lf 119307280507017)) (lf 4362592311) (lf 1135041812513980628) (lf 100066027552796))) (node (node (node (lf 11074117765) (lf 9297969756748374245422) (lf 11074117765) (lf 11074117765)) (node (lf 11745468587) (lf 140747421515796) (lf 11745468587) (lf 11745468587)) (lf 12544182333624451366932) (lf 3440941)) (node (node (lf 25840603766799) (lf 138554572243056) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 9445480653445977653284) (lf 12282388627) (lf 12282388627)) (lf 1594336947366314084) (lf 3441023)) (node (node (lf 7822122132367603810436) (lf 1098963531296833558) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106115288719513) (lf 1135039063399366828) (lf 7895981166252251250712)) (node (node (lf 1269899) (lf 1130522266879852612) (lf 1269899) (lf 1269899)) (lf 1581121) (lf 2056427) (lf 9298239962830412316700))) (node (node (node (lf 11208351879) (lf 117659421818926) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 13960003622) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426780905495) (lf 3350935)) (node (node (lf 783713206178758790) (lf 1130533257969762312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 8560262136579375169606) (lf 101716973740197) (lf 101716973740197)) (lf 15906676901) (lf 9297861653864642740240)) (node (node (lf 100615985504407) (lf 15973179502) (lf 100615985504407) (lf 100615985504407)) (lf 1564851) (lf 70926084153393) (lf 131951596797976)) (node (node (lf 999886538786652302) (lf 127557308735592) (lf 999886538786652302) (lf 999886538786652302)) (lf 6778691653) (lf 8658067521) (lf 7896026205547059920926))) (node (node (node (lf 1006739467) (lf 105565330604086) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 118759604551736) (lf 131403384971431) (lf 131403384971431)) (lf 729113) (lf 3318163)) (node (node (lf 1204243) (lf 1044920335097200652) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 16577781927) (lf 8855220860888101011472)) (node (node (lf 7896026205551489900678) (lf 1130511269750145062) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4094074909) (lf 7852679251) (lf 8855211860285916020764)) (node (node (lf 1026919682631049348) (lf 118756383326216) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4765294601) (lf 3260675) (lf 7084333445201925619756)))) (node (node (node (node (lf 1138823) (lf 117659287601196) (lf 1138823) (lf 1138823)) (node (lf 7046832165) (lf 140746884644876) (lf 7046832165) (lf 7046832165)) (lf 5839167571) (lf 3522845)) (node (node (lf 86321394720901) (lf 117661971955796) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703085) (lf 130856380121176) (lf 7583703085) (lf 7583703085)) (lf 1663131) (lf 3449251)) (node (node (lf 117108525670547) (lf 1044920335634071572) (lf 117108525670547) (lf 117108525670547)) (lf 1515577) (lf 8389501029) (lf 138548129792016)) (node (node (lf 119309428007061) (lf 140747891277872) (lf 119309428007061) (lf 119309428007061)) (lf 4228309039) (lf 2023543) (lf 7896071240443822080028))) (node (node (node (lf 13221798021) (lf 7896026214343152943150) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438154) (lf 7969732112650693017622) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 134704738771093) (lf 3178801)) (node (node (lf 87420906365067) (lf 10402988040) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638579237) (lf 1098968476816900132) (lf 31339638579237) (lf 31339638579237)) (lf 1925351) (lf 83572547584016)) (node (node (lf 17044108140551) (lf 16845684774) (lf 17044108140551) (lf 17044108140551)) (lf 105565532897432) (lf 7449960495) (lf 7822203197156533583896)) (node (node (lf 1279055281468424212) (lf 1153059506470518852) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 11806492703664705601584) (lf 1711438235534458940) (lf 94568603549726))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674276) (lf 135251071254566) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 8191327264458147414166) (lf 3506497)) (node (node (lf 26939175837705) (lf 1107970729612066824) (lf 26939175837705) (lf 26939175837705)) (lf 103916265447589) (lf 9003074085041038983332) (lf 6420241635954756255760)) (node (node (lf 118209782161559) (lf 17181925504) (lf 118209782161559) (lf 118209782161559)) (lf 1466539) (lf 141303419363565) (lf 7084261378811794538524)) (node (node (lf 1351717) (lf 1153040262265569368) (lf 1351717) (lf 1351717)) (lf 14228693124) (lf 8658067569) (lf 105563719991326))) (node (node (node (lf 11476787339) (lf 116560447045686) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 13960249412) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14564376728) (lf 3473761)) (node (node (lf 12013707411) (lf 10403037198) (lf 12013707411) (lf 12013707411)) (lf 93694038668630720082395158) (lf 131957033582820) (lf 98965710602256)) (node (node (lf 48929945346069) (lf 1130522264866586662) (lf 48929945346069) (lf 48929945346069)) (lf 8389107741) (lf 16443662515) (lf 7084333436405832597532)) (node (node (lf 127005875364007) (lf 7969732104954111623176) (lf 127005875364007) (lf 127005875364007)) (lf 7047159877) (lf 3514795) (lf 7822230229749414133804)))) (node (node (node (node (lf 872488965) (lf 116559775957036) (lf 872488965) (lf 872488965)) (node (lf 7046897713) (lf 91268994875406) (lf 7046897713) (lf 7046897713)) (lf 16309215443) (lf 3473695)) (node (node (lf 702640716170477700) (lf 1966192) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583834161) (lf 135255500439656) (lf 7583834161) (lf 7583834161)) (lf 16980353181) (lf 3391869)) (node (node (lf 117108525703317) (lf 85222217875478) (lf 117108525703317) (lf 117108525703317)) (lf 4362543159) (lf 139104127639725) (lf 7895909108658213191704)) (node (node (lf 972878684850667668) (lf 138002669436984) (lf 972878684850667668) (lf 972878684850667668)) (lf 516143) (lf 13798700558169410289718) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 105564793733166) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416805) (lf 101166076067876) (lf 59926672416805) (lf 59926672416805)) (lf 9003002017000365523092) (lf 3424565)) (node (node (lf 96217938927759) (lf 85221278351368) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 8560262118987189125158) (lf 64325255864357) (lf 64325255864357)) (lf 7047258181) (lf 6346382602065745772560)) (node (node (lf 30238650327059) (lf 16845930564) (lf 30238650327059) (lf 30238650327059)) (lf 516139) (lf 132507192058031) (lf 7084369463003828371480)) (node (node (lf 990895282651873428) (lf 1044943975603830854) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115624304824) (lf 9445872513900345000124) (lf 95668115193886))) (node (node (node (lf 84122371432583) (lf 117659824472116) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433647) (lf 1703984) (lf 1433647) (lf 1433647)) (lf 9076798001593970114710) (lf 3342663)) (node (node (lf 1225005488064790536) (lf 698139315498287116) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 134702591025301) (lf 6912794663) (lf 94567664025616)) (node (node (lf 100615985488007) (lf 882795697320525860) (lf 100615985488007) (lf 100615985488007)) (lf 2056363) (lf 141303419363537) (lf 8855148809891132719132)) (node (node (lf 55528894341157) (lf 81372987424776) (lf 55528894341157) (lf 55528894341157)) (lf 1468229559387742214) (lf 141304224686273) (lf 116558836432926))) (node (node (node (lf 1155085) (lf 9298239977124063477814) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 140750642741316) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827037) (lf 3195235)) (node (node (lf 1220629) (lf 137998239137806) (lf 1220629) (lf 1220629)) (lf 101717107957911) (lf 16108036326) (lf 100065222246416)) (node (node (lf 48929945329673) (lf 1107976778201088038) (lf 48929945329673) (lf 48929945329673)) (lf 16980123837) (lf 2007157) (lf 9297942725255005323292)) (node (node (lf 126456052375686) (lf 7969876220142187741192) (lf 126456052375686) (lf 126456052375686)) (lf 1663051) (lf 3326223) (lf 7084369473998944649260)))) (node (node (node (node (lf 10000343173) (lf 138550008840236) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786848202788) (lf 135249460641806) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 48933972254741) (lf 3326247)) (node (node (lf 774704907479523460) (lf 138552693194836) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11289920813158069854226) (lf 135255903092846) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 2883672) (lf 3539325)) (node (node (lf 99516339626117) (lf 972862741730230294) (lf 99516339626117) (lf 99516339626117)) (lf 3825639449) (lf 139104127590573) (lf 86871619387416)) (node (node (lf 253979) (lf 1107986673805738040) (lf 253979) (lf 253979)) (lf 12953575583) (lf 135805928128694) (lf 8855401011470265925660))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651620) (lf 127554355527716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48934106488855) (lf 3359035)) (node (node (lf 711647915559436422) (lf 114359612276744) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337380) (lf 8560181070686570725444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15638241477) (lf 7084252365015470014480)) (node (node (lf 87421443301523) (lf 16846094424) (lf 87421443301523) (lf 87421443301523)) (lf 1548467) (lf 62129856946225) (lf 9298023787849274884120)) (node (node (lf 1288046537603203086) (lf 1107994370387132486) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 140750441922744) (lf 210015311806526) (lf 98966650126366))) (node (node (node (lf 79174032212100) (lf 117659824472116) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026184060943) (lf 15972810800) (lf 61026184060943) (lf 61026184060943)) (lf 729175) (lf 3539285)) (node (node (lf 936828446616682632) (lf 828747552983023628) (lf 936828446616682632) (lf 936828446616682632)) (lf 9002857885867424759956) (lf 15638257831) (lf 9297933711458680799248)) (node (node (lf 6715326495144419672198) (lf 1107975678689460260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4362575917) (lf 141303419314385) (lf 6715389547731715719196)) (node (node (lf 98967590576260) (lf 101164197019656) (lf 98967590576260) (lf 98967590576260)) (lf 126458200121478) (lf 17248944320) (lf 9298239963929923944478))) (node (node (node (lf 1946296333) (lf 131954281152576) (lf 1946296333) (lf 1946296333)) (node (lf 62125695688749) (lf 140750776959046) (lf 62125695688749) (lf 62125695688749)) (lf 1810587) (lf 3244399)) (node (node (lf 46732801155093) (lf 1044920335231418382) (lf 46732801155093) (lf 46732801155093)) (lf 100617327796375) (lf 16040960235) (lf 9298023783451228373008)) (node (node (lf 10330573028832560988168) (lf 108862053597232) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12684992669) (lf 139104664576181) (lf 9297969746852769595420)) (node (node (lf 7046750245) (lf 8560181037701221892104) (lf 7046750245) (lf 7046750245)) (lf 7315480589) (lf 3277077) (lf 9297978762848117375020))))) (node (node (node (node (node (lf 1106053) (lf 105564659515436) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 9395634188) (lf 7046750217) (lf 7046750217)) (lf 1712272) (lf 3440925)) (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688721) (lf 17181573248) (lf 62125695688721) (lf 62125695688721)) (lf 2056403) (lf 3482023)) (node (node (lf 99516071190675) (lf 1130538755930636302) (lf 99516071190675) (lf 99516071190675)) (lf 9076626847213796245654) (lf 8389533805) (lf 117657408552976)) (node (node (lf 119309428007063) (lf 138004279394352) (lf 119309428007063) (lf 119309428007063)) (lf 4362592303) (lf 1135041812513849524) (lf 9297978754052024352796))) (node (node (node (lf 13221601413) (lf 7084369475098456277038) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 90170020102166) (lf 11611234443) (lf 11611234443)) (lf 12544308436063486623764) (lf 3457325)) (node (node (lf 25840603750411) (lf 698134917183275016) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308953267) (lf 972867685371478052) (lf 16308953267) (lf 16308953267)) (lf 1892581) (lf 3506559)) (node (node (lf 7822230218758660702340) (lf 1107970730551590934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115288703129) (lf 1957999) (lf 94568200896536)) (node (node (lf 1286173) (lf 1044942876092203076) (lf 1286173) (lf 1286173)) (lf 11806208975238779568176) (lf 2072701) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 131953073193006) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125901) (lf 118758396592166) (lf 130303739125901) (lf 130303739125901)) (lf 12618104419557713788950) (lf 3375425)) (node (node (lf 1187857) (lf 1071941932593037320) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 9445777909713082318918) (lf 101716973740181) (lf 101716973740181)) (lf 16443547845) (lf 6346391609265000529936)) (node (node (lf 118208171548823) (lf 16846274670) (lf 118208171548823) (lf 118208171548823)) (lf 1564843) (lf 13577380161132323242032) (lf 138548666662936)) (node (node (lf 999903581552459926) (lf 138004280246376) (lf 999903581552459926) (lf 999903581552459926)) (lf 5704818693) (lf 1056881) (lf 8855256897381701435422))) (node (node (node (lf 9597722763) (lf 9298023804341949300790) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 135252279214136) (lf 131404458746023) (lf 131404458746023)) (lf 119311441764505) (lf 3375457)) (node (node (lf 1543675923) (lf 1062934733606715404) (lf 1543675923) (lf 1543675923)) (lf 65424767508503) (lf 15503777959) (lf 95667175669776)) (node (node (lf 7896026205551422750854) (lf 1130512369261789222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389107765) (lf 7986896947) (lf 94568469331996)) (node (node (lf 3691372583) (lf 127552476479496) (lf 3691372583) (lf 3691372583)) (lf 7047159879) (lf 3293443) (lf 95669054717996)))) (node (node (node (node (lf 1204359) (lf 131952938975276) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 738667307924226060) (lf 3825508361) (lf 3825508361)) (lf 12470512451469814947858) (lf 3359007)) (node (node (lf 95117487743109) (lf 1736788) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605713) (lf 135254426697816) (lf 35737416605713) (lf 35737416605713)) (lf 9224371956932425629850) (lf 3187075)) (node (node (lf 117110136283283) (lf 16845553686) (lf 117110136283283) (lf 117110136283283)) (lf 35737953558581) (lf 8389500973) (lf 6420169582758764707864)) (node (node (lf 119309428007049) (lf 882806692436803640) (lf 119309428007049) (lf 119309428007049)) (lf 4228309023) (lf 7986896983) (lf 8855301932278463594524))) (node (node (node (lf 7231862348606289805445) (lf 8855256906177794457646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 9076770944255903072278) (lf 1417261) (lf 1417261)) (lf 134704470204565) (lf 3277107)) (node (node (lf 96216999387275) (lf 738675560167014408) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638579221) (lf 8560262117887677497380) (lf 31339638579221) (lf 31339638579221)) (lf 1990887) (lf 83572547584016)) (node (node (lf 30238650343447) (lf 1269808) (lf 30238650343447) (lf 30238650343447)) (lf 105565532881048) (lf 7449927727) (lf 95667712540696)) (node (node (lf 1279055281468424204) (lf 138002669551686) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 11806492703664705568816) (lf 141304224719085) (lf 8855211861385427648542))) (node (node (node (lf 7305658333200028598407) (lf 105565196386356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062944631225090188) (lf 12348489776) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076798002144061571222) (lf 3522881)) (node (node (lf 1224988445433233416) (lf 1130538755527983112) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 103916265447573) (lf 7047274535) (lf 6641602564839673528336)) (node (node (lf 100615985488019) (lf 747687708499165220) (lf 100615985488019) (lf 100615985488019)) (lf 1466523) (lf 132507192107217) (lf 86871887822876)) (node (node (lf 3557138469) (lf 1071984265065775208) (lf 3557138469) (lf 3557138469)) (lf 15302434948) (lf 70926889525313) (lf 131951999451166))) (node (node (node (lf 13624270987) (lf 8855401025763917086774) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 118760409858116) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564360344) (lf 3490145)) (node (node (lf 12013723795) (lf 16845488142) (lf 12013723795) (lf 12013723795)) (lf 93696104730989123407855654) (lf 131957033582820) (lf 9297969740255699828752)) (node (node (lf 31337759301641) (lf 1044926383417786406) (lf 31337759301641) (lf 31337759301641)) (lf 12953559221) (lf 16577880275) (lf 95667980976156)) (node (node (lf 100067236438150) (lf 7969741112153366380552) (lf 100067236438150) (lf 100067236438150)) (lf 5973254153) (lf 3547567) (lf 7896017206044386557996)))) (node (node (node (node (lf 1409392645) (lf 8855401020266358947884) (lf 1409392645) (lf 1409392645)) (node (lf 7046832137) (lf 9529851918) (lf 7046832137) (lf 7046832137)) (lf 14430134419) (lf 3490079)) (node (node (lf 774698310208405636) (lf 2064508) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446929) (lf 140753058660456) (lf 62126769446929) (lf 62126769446929)) (lf 14967038111) (lf 3416479)) (node (node (lf 99516071190661) (lf 882790749182656534) (lf 99516071190661) (lf 99516071190661)) (lf 35737953558553) (lf 139104396091621) (lf 85772107743256)) (node (node (lf 972878684850667656) (lf 1130522266074546232) (lf 972878684850667656) (lf 972878684850667656)) (lf 516127) (lf 135805189939383) (lf 1277980))) (node (node (node (lf 2617368583) (lf 7822284274044454305838) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416781) (lf 108862657576996) (lf 59926672416781) (lf 59926672416781)) (lf 9003002018649834291348) (lf 3473717)) (node (node (lf 96217938911371) (lf 137997836484616) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 1153029265336860720) (lf 64325255864341) (lf 64325255864341)) (lf 7852630117) (lf 6420169578360718196752)) (node (node (lf 47830836371475) (lf 16845946950) (lf 47830836371475) (lf 47830836371475)) (lf 417835) (lf 131957436268774) (lf 100065759117336)) (node (node (lf 990895282651873420) (lf 1130531063107223622) (lf 990895282651873420) (lf 990895282651873420)) (lf 1153027620231151800) (lf 9445872513899808129212) (lf 7822203200455068467230))) (node (node (node (lf 84122371432581) (lf 1474612) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349391) (lf 14496235568) (lf 26941189349391) (lf 26941189349391)) (lf 1777753) (lf 3391821)) (node (node (lf 114908697059465) (lf 10403020812) (lf 114908697059465) (lf 114908697059465)) (lf 134702322458773) (lf 16040927463) (lf 7822194185559232315408)) (node (node (lf 118208171532423) (lf 1044925283906158628) (lf 118208171532423) (lf 118208171532423)) (lf 2056347) (lf 141303419347177) (lf 86871887822876)) (node (node (lf 55528894275589) (lf 90169080578056) (lf 55528894275589) (lf 55528894275589)) (lf 15436792007) (lf 17249042672) (lf 8855401012569777553438))) (node (node (node (lf 24740957888523) (lf 138550679928886) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719405) (lf 118760544075846) (lf 3288719405) (lf 3288719405)) (lf 1810643) (lf 3309923)) (node (node (lf 46731190509587) (lf 891797947900542990) (lf 46731190509587) (lf 46731190509587)) (lf 105015777091751) (lf 16108036324) (lf 9297978747454954586128)) (node (node (lf 48932092846101) (lf 1153012774474874918) (lf 48932092846101) (lf 48932092846101)) (lf 12685058221) (lf 68727329300533) (lf 7896017197248293535772)) (node (node (lf 1035927981531652230) (lf 8560172030501967134728) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15705137290) (lf 3457297) (lf 100067101294636)))) (node (node (node (node (lf 11074084997) (lf 6715425586424339398702) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 140747018862606) (lf 1400875) (lf 1400875)) (lf 64327403610133) (lf 3457321)) (node (node (lf 1171471) (lf 131955757547606) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 140753863966836) (lf 12282405043) (lf 12282405043)) (lf 23623368792) (lf 3359103)) (node (node (lf 117108525670533) (lf 1044920335768289302) (lf 117108525670533) (lf 117108525670533)) (lf 4362543129) (lf 1080994218402152620) (lf 6420241640352802766872)) (node (node (lf 1286299) (lf 1130512371275055172) (lf 1286299) (lf 1286299)) (lf 12819292335) (lf 135805122822326) (lf 117658213859356))) (node (node (node (lf 11208302727) (lf 1425454) (lf 11208302727) (lf 11208302727)) (node (lf 90673421184014633310388236) (lf 135250937036836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 65426915254295) (lf 3391803)) (node (node (lf 783705509597364358) (lf 138002669043720) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 9445624786226239815748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15638241445) (lf 85771570872336)) (node (node (lf 100615582834835) (lf 15570526312) (lf 100615582834835) (lf 100615582834835)) (lf 1548459) (lf 70926084202601) (lf 1245208)) (node (node (lf 1288063580369010710) (lf 1130538759688732742) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 140750441906360) (lf 210015311740990) (lf 98966650126366))) (node (node (node (lf 83572078723204) (lf 131953475846196) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049810447) (lf 16509747248) (lf 61026049810447) (lf 61026049810447)) (lf 5973401625) (lf 3490135)) (node (node (lf 114358941237388) (lf 882790748511567884) (lf 114358941237388) (lf 114358941237388)) (lf 9002839869819446395028) (lf 16040911047) (lf 6715398548333900709904)) (node (node (lf 7895918115861830975622) (lf 1153011674963247140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362575901) (lf 1153054011731837160) (lf 7084324429206577840156)) (node (node (lf 125356406571173) (lf 107761266884616) (lf 125356406571173) (lf 125356406571173)) (lf 126458200121478) (lf 3195139) (lf 138549069316126))) (node (node (node (lf 3020038157) (lf 1572928) (lf 3020038157) (lf 3020038157)) (node (lf 4362477615) (lf 14497218648) (lf 4362477615) (lf 4362477615)) (lf 1827027) (lf 3285391)) (node (node (lf 46731190509573) (lf 1130531059349127182) (lf 46731190509573) (lf 46731190509573)) (lf 135801968320663) (lf 15906726059) (lf 131951059927056)) (node (node (lf 10330573028832560971784) (lf 138001997414448) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 16980091053) (lf 139104664461525) (lf 7084369465202851627036)) (node (node (lf 3825606695) (lf 9445624753240890982408) (lf 3825606695) (lf 3825606695)) (lf 7315431437) (lf 3277079) (lf 105564659515436))))) (node (node (node (node (node (lf 1138821) (lf 9298023798844391161900) (lf 1138821) (lf 1138821)) (node (lf 3825606693) (lf 13959790604) (lf 3825606693) (lf 3825606693)) (lf 16107839632) (lf 3473693)) (node (node (lf 95117487743115) (lf 131954281152576) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477613) (lf 127557845188696) (lf 4362477613) (lf 4362477613)) (lf 1728667) (lf 3211639)) (node (node (lf 117108257235091) (lf 698140415546802196) (lf 117108257235091) (lf 117108257235091)) (lf 9076653869361651826838) (lf 68727060930605) (lf 131951059927056)) (node (node (lf 101715094446217) (lf 130852286480432) (lf 101715094446217) (lf 101715094446217)) (lf 4362592287) (lf 1103514964915290292) (lf 105563585773596))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 118757322850326) (lf 11745452171) (lf 11745452171)) (lf 134704738771141) (lf 3506477)) (node (node (lf 9961448974183116652550) (lf 1130481580922486792) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1089971177462849682) (lf 1044925280483147812) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1925349) (lf 6715299469142098378768)) (node (node (lf 1237015) (lf 11007123492) (lf 1237015) (lf 1237015)) (lf 864792845495992472) (lf 7584211051) (lf 9297933715856727310360)) (node (node (lf 10478020865789331144716) (lf 1130534361507938372) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 96718788228421268288241712) (lf 14020102025498824900668) (lf 6641602572536254922782))) (node (node (node (lf 11208417415) (lf 138550143057966) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 127554489745446) (lf 130303739076749) (lf 130303739076749)) (lf 135804250415303) (lf 3408193)) (node (node (lf 26939175854093) (lf 1130534357481406472) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 9445840970003470270552) (lf 134702322573477) (lf 134702322573477)) (lf 16443547813) (lf 6715326490739862650896)) (node (node (lf 100615582834823) (lf 16510050422) (lf 100615582834823) (lf 100615582834823)) (lf 1564827) (lf 13577380161132188991536) (lf 6346391615862070296604)) (node (node (lf 999903581552459918) (lf 130855843618926) (lf 999903581552459918) (lf 999903581552459918)) (lf 6778560517) (lf 8657969217) (lf 100066161770526))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 140749837434936) (lf 131403384938639) (lf 131403384938639)) (lf 14564376788) (lf 3408225)) (node (node (lf 5570207763) (lf 1098963530625744908) (lf 5570207763) (lf 5570207763)) (lf 65424633258007) (lf 860261) (lf 7084360451406527102992)) (node (node (lf 1253401) (lf 114360350629926) (lf 1253401) (lf 1253401)) (lf 4094009373) (lf 16577896691) (lf 9297933718055750565916)) (node (node (lf 10847144912193109417990) (lf 135249057988616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5973270537) (lf 3391749) (lf 95669054717996)))) (node (node (node (node (lf 1204363) (lf 1409068) (lf 1204363) (lf 1204363)) (node (lf 7046733833) (lf 9445471633052583362572) (lf 7046733833) (lf 7046733833)) (lf 14430150867) (lf 3408159)) (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 140751984918616) (lf 62126769446957) (lf 62126769446957)) (lf 16980353237) (lf 3219847)) (node (node (lf 86321931657349) (lf 738675561106538518) (lf 86321931657349) (lf 86321931657349)) (lf 3825655861) (lf 139104396091627) (lf 7084252369413516525592)) (node (node (lf 828746454143238280) (lf 1130511270958104632) (lf 828746454143238280) (lf 828746454143238280)) (lf 516151) (lf 7986798679) (lf 105563585773596))) (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 91270471270436) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406036) (lf 3326259)) (node (node (lf 87420906365063) (lf 747682759421771784) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987412517) (lf 972868784883105830) (lf 64324987412517) (lf 64324987412517)) (lf 1990891) (lf 9297843639466133225488)) (node (node (lf 47830836387863) (lf 12349300792) (lf 47830836387863) (lf 47830836387863)) (lf 516157) (lf 13503521126143666995246) (lf 9297942723055982067736)) (node (node (lf 846763051944411276) (lf 972886381565771846) (lf 846763051944411276) (lf 846763051944411276)) (lf 11806492703664571351088) (lf 141304224653533) (lf 94568603549726))) (node (node (node (lf 1122313) (lf 7896071253637961613364) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674252) (lf 13153894448) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 9076770979996205891734) (lf 3547567)) (node (node (lf 1225005488064806924) (lf 1153006725885853704) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 101716973625493) (lf 7986864231) (lf 6715389541134645952528)) (node (node (lf 118208171532435) (lf 90170355744804) (lf 118208171532435) (lf 118208171532435)) (lf 2056371) (lf 141303419363561) (lf 7822131141761518780444)) (node (node (lf 6778429477) (lf 1108013062084804712) (lf 6778429477) (lf 6778429477)) (lf 125358554259588) (lf 8658067521) (lf 1294366))) (node (node (node (lf 13624500363) (lf 117659958689846) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 127556503011396) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 680011) (lf 3514795)) (node (node (lf 14161436819) (lf 747682759824424974) (lf 14161436819) (lf 14161436819)) (lf 93696104730989123407855638) (lf 131957033582820) (lf 100065222246416)) (node (node (lf 48932092846103) (lf 1130531060959739942) (lf 48932092846103) (lf 48932092846103)) (lf 12953559213) (lf 16309182643) (lf 7895990175650529263644)) (node (node (lf 126456052433063) (lf 972852292208689160) (lf 126456052433063) (lf 126456052433063)) (lf 7046995977) (lf 3162383) (lf 98967589650476)))) (node (node (node (node (lf 78582687194285503361908741) (lf 117659287601196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7046897673) (lf 13959806990) (lf 7046897673) (lf 7046897673)) (lf 1744981) (lf 3522847)) (node (node (lf 774704907479523466) (lf 117661971955796) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91882494649641645491191824) (lf 135255768875116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14967029918) (lf 3473789)) (node (node (lf 117108257235077) (lf 891797948437413910) (lf 117108257235077) (lf 117108257235077)) (lf 4362543157) (lf 132507057823917) (lf 6420178589958019465240)) (node (node (lf 972878684850651272) (lf 1044936279022436408) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575607) (lf 135805928259798) (lf 138548935098396))) (node (node (node (lf 4764917767) (lf 7896071250339426730030) (lf 4764917767) (lf 4764917767)) (node (lf 59926403915789) (lf 13959987236) (lf 59926403915789) (lf 59926403915789)) (lf 1761367) (lf 3359031)) (node (node (lf 96217938911367) (lf 828747552714588168) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 1108004263508508720) (lf 64324987297813) (lf 64324987297813)) (lf 15906709733) (lf 6641530507245635469328)) (node (node (lf 47832447049751) (lf 1704091) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455200006170) (lf 131407344877742) (lf 9297978751853001097240)) (node (node (lf 8117414155484147122316) (lf 1071965573368102982) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151800) (lf 9335178535360133824700) (lf 95668115193886))) (node (node (node (lf 684626317392527492) (lf 116560312827956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941189316623) (lf 15570108464) (lf 26941189316623) (lf 26941189316623)) (lf 5973401685) (lf 3162451)) (node (node (lf 114908697043081) (lf 738675560435449868) (lf 114908697043081) (lf 114908697043081)) (lf 6936804533563976614036) (lf 16577798375) (lf 8855211853688846254096)) (node (node (lf 118209782210711) (lf 1062939682415673380) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150015983770) (lf 132507057856721) (lf 9297870667660967264284)) (node (node (lf 99517413499013) (lf 91268592222216) (lf 99517413499013) (lf 99517413499013)) (lf 14362927238) (lf 17249042624) (lf 117658348077086))) (node (node (node (lf 1946263563) (lf 116561118134336) (lf 1946263563) (lf 1946263563)) (node (lf 35737416622125) (lf 127556637229126) (lf 35737416622125) (lf 35737416622125)) (lf 1810635) (lf 3342691)) (node (node (lf 29139004497941) (lf 1130512367651176462) (lf 29139004497941) (lf 29139004497941)) (lf 101717107859607) (lf 7449976939) (lf 7822284257551779889168)) (node (node (lf 48932092846089) (lf 101165472088112) (lf 48932092846089) (lf 48932092846089)) (lf 12685058205) (lf 68727329169461) (lf 8855247889082935050268)) (node (node (lf 3288653861) (lf 9445615746041636225032) (lf 3288653861) (lf 3288653861)) (lf 7315480645) (lf 3522833) (lf 8855256905078282829868)))) (node (node (node (node (lf 13221568645) (lf 7896017207143898185774) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 101165002326036) (lf 3154485291) (lf 3154485291)) (lf 64327135043605) (lf 3195179)) (node (node (lf 17043571204107) (lf 9298239994716249522262) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 747687701318516772) (lf 12148170899) (lf 12148170899)) (lf 2883712) (lf 3383707)) (node (node (lf 117110136348821) (lf 1130531059885998102) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 1135039063399415980) (lf 7084324427007554584600)) (node (node (lf 1302683) (lf 114362363895876) (lf 1302683) (lf 1302683)) (lf 12819292319) (lf 2072827) (lf 9298122869240100470812))) (node (node (node (lf 13355786375) (lf 116559910174766) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 140748495257636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 47834326425623) (lf 3506491)) (node (node (lf 783713206245908618) (lf 1130522262853320712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025196665124454420) (lf 8560262135479863541828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 16443613413) (lf 8855139796094808195088)) (node (node (lf 118207768879251) (lf 16846225512) (lf 118207768879251) (lf 118207768879251)) (lf 1548443) (lf 62129856913457) (lf 116558433779736)) (node (node (lf 1288063580369010702) (lf 1153059506604736582) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1613893) (lf 2105473) (lf 9297969747952281223198))) (node (node (node (lf 83572548509830) (lf 138550545711156) (lf 83572548509830) (lf 83572548509830)) (node (lf 61026049777679) (lf 17180917808) (lf 61026049777679) (lf 61026049777679)) (lf 729173) (lf 3359067)) (node (node (lf 114358941237384) (lf 1130512367516958732) (lf 114358941237384) (lf 114358941237384)) (lf 9002857884217955877012) (lf 16040911015) (lf 7084333429808762830864)) (node (node (lf 7896026205551489900690) (lf 91269867372582) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8389140541) (lf 1153054011731837136) (lf 94568469331996)) (node (node (lf 125355869642884) (lf 108860778528776) (lf 125355869642884) (lf 125355869642884)) (lf 5973270597) (lf 3219847) (lf 6641611587432091074604))) (node (node (node (lf 24740957888517) (lf 138551351017536) (lf 24740957888517) (lf 24740957888517)) (node (lf 3288719377) (lf 15570960488) (lf 3288719377) (lf 3288719377)) (lf 1827019) (lf 3342703)) (node (node (lf 46732801187861) (lf 1071941932995690510) (lf 46732801187861) (lf 46732801187861)) (lf 7010591510958326464662) (lf 9224444023324234301610) (lf 1179664)) (node (node (lf 101715094462613) (lf 16846028848) (lf 101715094462613) (lf 101715094462613)) (lf 16980091037) (lf 139104664461493) (lf 100066027552796)) (node (node (lf 3288653833) (lf 8560262102494514708488) (lf 3288653833) (lf 3288653833)) (lf 182523896823820) (lf 3424537) (lf 7822284272944942678060))))) (node (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 135249326424076) (lf 3288637449) (lf 3288637449)) (lf 16107839632) (lf 3490077)) (node (node (lf 95118293049483) (lf 138551351017536) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288702993) (lf 129756868477016) (lf 3288702993) (lf 3288702993)) (lf 2056395) (lf 3252619)) (node (node (lf 99516339626131) (lf 1130512368053829652) (lf 99516339626131) (lf 99516339626131)) (lf 9076653868811560468630) (lf 7584194605) (lf 9298239956233342550032)) (node (node (lf 119307280490633) (lf 135250333057072) (lf 119307280490633) (lf 119307280490633)) (lf 532543) (lf 1135041811574325428) (lf 7822284264148849655836))) (node (node (node (lf 13221666949) (lf 7822239238048180518958) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 135249997512726) (lf 15772016811) (lf 15772016811)) (lf 119311307415701) (lf 3457327)) (node (node (lf 9961448981879765196806) (lf 1130485978969063432) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1482805) (lf 1062939679261065252) (lf 1482805) (lf 1482805)) (lf 1990885) (lf 7084234350616960499728)) (node (node (lf 17044108140563) (lf 11141341222) (lf 17044108140563) (lf 17044108140563)) (lf 101717040857240) (lf 7584210991) (lf 6641611576436974796824)) (node (node (lf 1279038238836817932) (lf 1130538759554515012) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 11806492703664705601592) (lf 1711438235534524476) (lf 7084324430306089467934))) (node (node (node (lf 13355901063) (lf 100067638165556) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 130853024677926) (lf 846771849111306380) (lf 846771849111306380)) (lf 9076798002144061571270) (lf 3473729)) (node (node (lf 26939175854089) (lf 1130537656016338952) (lf 26939175854089) (lf 26939175854089)) (lf 134702322573461) (lf 15369543845) (lf 86871082516496)) (node (node (lf 118207768879239) (lf 17181139072) (lf 118207768879239) (lf 118207768879239)) (lf 2056383) (lf 132507192107241) (lf 6715326497336932417564)) (node (node (lf 8191210140077751713934) (lf 1130531064315183192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 15302557893) (lf 1056833) (lf 9297978755151535980574))) (node (node (node (lf 13624254603) (lf 1490998) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 108864805060676) (lf 855780147877691534) (lf 855780147877691534)) (lf 119311374647448) (lf 3440993)) (node (node (lf 10134659219) (lf 698140415144149006) (lf 10134659219) (lf 10134659219)) (lf 65424633159703) (lf 925801) (lf 98965710602256)) (node (node (lf 31337759301653) (lf 138002669289510) (lf 31337759301653) (lf 31337759301653)) (lf 8389107757) (lf 16443662547) (lf 6715398554930970476572)) (node (node (lf 100617059360903) (lf 140746616209416) (lf 100617059360903) (lf 100617059360903)) (lf 7047012361) (lf 3416479) (lf 98967589650476)))) (node (node (node (node (lf 80273610948740) (lf 138550008840236) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825606665) (lf 1062963870664851468) (lf 3825606665) (lf 3825606665)) (lf 14295916691) (lf 3440927)) (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477585) (lf 130857453863016) (lf 4362477585) (lf 4362477585)) (lf 14832803997) (lf 3375485)) (node (node (lf 99516339658901) (lf 747682760361295894) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 132507057873069) (lf 85772107743256)) (node (node (lf 972861642219094152) (lf 1130512370469748792) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228243487) (lf 7986667575) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 9297978763947629002798) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 11006246948) (lf 26941055082509) (lf 26941055082509)) (lf 9002984002601856041108) (lf 3391797)) (node (node (lf 96216999387271) (lf 1130494775062216712) (lf 96216999387271) (lf 96216999387271)) (node (lf 64324987412501) (lf 1062940778772693030) (lf 64324987412501) (lf 64324987412501)) (lf 133056612319460) (lf 5829873768000938803216)) (node (node (lf 47832447000599) (lf 13154607172) (lf 47832447000599) (lf 47832447000599)) (lf 499755) (lf 132507192090799) (lf 98966247473176)) (node (node (lf 990878240020267148) (lf 1130522267014070342) (lf 990878240020267148) (lf 990878240020267148)) (lf 141300197744825) (lf 9445872513900345131196) (lf 6641611579735509680158))) (node (node (node (lf 1677860873) (lf 105565196386356) (lf 1677860873) (lf 1677860873)) (node (lf 1062952877763625100) (lf 13288128560) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 9076798002144061472918) (lf 3227975)) (node (node (lf 1225005488064806920) (lf 1153059502443986952) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 134702591025317) (lf 7986798663) (lf 7084324422609508073488)) (node (node (lf 118209782145171) (lf 828752501791981604) (lf 118209782145171) (lf 118209782145171)) (lf 1400987) (lf 132507192074449) (lf 7895918118056491204636)) (node (node (lf 29140078338053) (lf 1153055653616320539) (lf 29140078338053) (lf 29140078338053)) (lf 125358554259588) (lf 8657969217) (lf 138549069316126))) (node (node (node (lf 7453250302387237781643) (lf 131953610063926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 135253084520516) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 190221015138330) (lf 3539297)) (node (node (lf 7748434236364146507923) (lf 85221681004558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957927) (lf 15638249700) (lf 8855256889685120040976)) (node (node (lf 31337759285257) (lf 1071947981182058534) (lf 31337759285257) (lf 31337759285257)) (lf 12953559197) (lf 9224480056519836713138) (lf 95667980976156)) (node (node (lf 126455515504774) (lf 7305793433487435923464) (lf 126455515504774) (lf 126455515504774)) (lf 7047159817) (lf 3244303) (lf 9297969755648862617644)))) (node (node (node (node (lf 9463472261) (lf 131952938975276) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606016802824) (lf 130851414065166) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 64327135158293) (lf 3227943)) (node (node (lf 774704907278172292) (lf 131955623329876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 140753327095916) (lf 3691421747) (lf 3691421747)) (lf 23623368792) (lf 3506557)) (node (node (lf 117110136316053) (lf 1130512368188047382) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 139104396091565) (lf 86871619387416)) (node (node (lf 237595) (lf 1130531062167699512) (lf 237595) (lf 237595)) (lf 12953575599) (lf 135805928259766) (lf 116558702215196))) (node (node (node (lf 9597689991) (lf 116559910174766) (lf 9597689991) (lf 9597689991)) (node (lf 90671650296583557193433100) (lf 118758262374436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 65426915254343) (lf 3424567)) (node (node (lf 6420178585566483398790) (lf 882790748243132424) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93089501971846011145191444) (lf 7969885260326791331908) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16443580645) (lf 6715317483540607893520)) (node (node (lf 84023517546404981246148614) (lf 14496235547) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564861) (lf 1974385) (lf 105563317338136)) (node (node (lf 1302559) (lf 1130534361642156102) (lf 1302559) (lf 1302559)) (lf 140750441922748) (lf 8658018415) (lf 9297942726354516951070))) (node (node (node (lf 684626317392527492) (lf 8855401024664405458996) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026184060967) (lf 15838576688) (lf 61026184060967) (lf 61026184060967)) (lf 48934106603545) (lf 3391829)) (node (node (lf 79724123619464) (lf 747682759690207244) (lf 79724123619464) (lf 79724123619464)) (lf 9002857885867424759972) (lf 15638257863) (lf 94567664025616)) (node (node (lf 118209782145159) (lf 1071946881670430756) (lf 118209782145159) (lf 118209782145159)) (lf 4362575925) (lf 141303419347153) (lf 6420241642551826022428)) (node (node (lf 125906229502117) (lf 9127198728) (lf 125906229502117) (lf 125906229502117)) (lf 15436669062) (lf 141304157569216) (lf 131951999451166))) (node (node (node (lf 24740957921293) (lf 117660629778496) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 135253218738246) (lf 26941189365777) (lf 26941189365777)) (lf 2056413) (lf 3211631)) (node (node (lf 46731190542357) (lf 972862741193359374) (lf 46731190542357) (lf 46731190542357)) (lf 135802102669479) (lf 7449960523) (lf 105562780467216)) (node (node (lf 10330573028832560988180) (lf 138001863180336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16980091061) (lf 139104664576213) (lf 98966515908636)) (node (node (lf 2617548809) (lf 7969885227341442498568) (lf 2617548809) (lf 2617548809)) (lf 5033730061) (lf 3178773) (lf 100067101294636)))) (node (node (node (node (lf 10000375941) (lf 98967723868206) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783114616842) (lf 118757188632596) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 12544308436063486623812) (lf 3391789)) (node (node (lf 17043571204103) (lf 138552827412566) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 7969741127546529169444) (lf 16308936883) (lf 16308936883)) (lf 23623368792) (lf 3408255)) (node (node (lf 6641530511650192507012) (lf 1071941933532561430) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 1135037413930598572) (lf 94568200896536)) (node (node (lf 1269907) (lf 138002669535300) (lf 1269907) (lf 1269907)) (lf 12819226783) (lf 2056435) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 8855401021365870575662) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 11140464678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 65426781003799) (lf 3522875)) (node (node (lf 783713206245908614) (lf 1044920334828765192) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 9445777908613570691140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 15906676933) (lf 85771570872336)) (node (node (lf 87421443301511) (lf 15838961772) (lf 87421443301511) (lf 87421443301511)) (lf 2056381) (lf 70926084202545) (lf 117657945423896)) (node (node (lf 855771350710796430) (lf 138003206504536) (lf 855771350710796430) (lf 855771350710796430)) (lf 696389) (lf 1056893) (lf 7084369466302363254814))) (node (node (node (lf 83572548509828) (lf 105565330604086) (lf 83572548509828) (lf 83572548509828)) (node (lf 91276186993368266130636814) (lf 13960151096) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 5973385241) (lf 3391835)) (node (node (lf 114358941221000) (lf 114359612309516) (lf 114358941221000) (lf 114358941221000)) (lf 9002857885867424645268) (lf 16577781959) (lf 95667175669776)) (node (node (lf 7896026202252887867526) (lf 882796796832153638) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094074925) (lf 7986913395) (lf 7895981168451274506268)) (node (node (lf 125356406513796) (lf 13959757832) (lf 125356406513796) (lf 125356406513796)) (lf 7047012421) (lf 3227907) (lf 6715398563727063498796))) (node (node (node (lf 1946263557) (lf 116561118134336) (lf 1946263557) (lf 1946263557)) (node (lf 35737416622097) (lf 15973613678) (lf 35737416622097) (lf 35737416622097)) (lf 2056415) (lf 3375473)) (node (node (lf 83418980840614172431630340) (lf 1130534357884059662) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 9076653869361651925158) (lf 1941613) (lf 138548129792016)) (node (node (lf 101715094462601) (lf 138003205521456) (lf 101715094462601) (lf 101715094462601)) (lf 1564735) (lf 139104664330421) (lf 7896026204447548293148)) (node (node (lf 7046832167) (lf 9445777875628221857800) (lf 7046832167) (lf 7046832167)) (lf 182526178525196) (lf 3375389) (lf 7896071249239915102252))))))
set_option maxRecDepth 524288 in
private def p19684 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a261cc83b68d071d0422d889a8a8f134c2a3467b8c022b2a33ac33b0365177e2ef80a48ce71354277466d86de0eb2335c399037d198614e80ee8bdf20e409a88248bbf17bc2ef465f803a12e41e5465d87362bda32ac083001d194e26e81ee8bf317e400040a78066029a326c19b15cd19061b38b6889fb168427e463b87422dba090c59d024106f60cc81bc8357065c0d541a5832e06920d3c197034d06ee0cc81ba837306640dc46098c9a18222fac64d0be918d6336866a8533190414c45e38cc2178a30dc6830c3517ce34185f28c631a2431845e58d26179219ac6930669005634980148c5b1a4c329446f8d3a11ba315c69d0c69178633d85e0843f1a3410f440b8d16102a250c6750941187633984a088df197423745e58cbe11ba205c65508150cd631d8334853318b414c45e18c560a6210fc61d043d00562f280148003178400045df8bbe00022f1c5e300012c7e0cd8b1e96c3062c02e4afb872e2bea077c19f01dd15be2cf856e835b066c0d641af833606ba0dac19b036916c62ce85b08b5f16742d741c1833a07020e3c19d038d06fe0ce81be8b6b16742da4b5186d2169a589c04916252bc609c800e849f02a4007424b84960cec127463d89b60f5a303c39b15e1098e30383350cda18f2130c03b16a21374130826316c11866320861896c307c4595c2ef06a91a4613f872a8d0f0bdc342c4e103d919f620f86798cca195e349865685f7011417d8b6080cf019c245467189c21a42327c1851655185e29684a10cee1a3433845f189ae00f41eb459188ba1cf2268c4cd09ea164450f8684814f09542688b730cf219f434386410c9e185c2f883d103ca04d40534b7389ea14e429645ed8d1617b25b8c1871657006402d40278972109c01346398d3a18e419a44338aca1652214c42908d510be217847308652c7e24781ae943b13ac25782270a5e09b2165c4d914390b0e16582c306a90bc61788354961b15a41aa4a1f8d1a19c42504a1d897213ba348c2f703e117ee0be8b2a8a8f151c58f44c38c021832227c22706a9009e01383cc889b113423d844e82b301240ac4305898610943484181830200e402d430386060d0418244b7896e13ba2f7c6870bdd056e001815a85bf19ec2fd42db80860f5a0bac2df06720b6a0b8c049161905be0a18493089505860b08a1d02e229820b0c16f02ea287a0aec161001605725b7c3150b052db654d8a3d056a28825b5c02103b1161e1c2841a8b071cbc18d884e8a43161c25385828a3b1484252851c96d301ec59f850b047a2d9e34a86238d06188a5b2c4c703c107ce1ce839f03e52d8e1cd82fc96bb018c049459b8b3a17522ccc5990956166a084c10916b92d8627081f296bf0e5c58b463f866a193431f46a18d4218de34486368857130c1e7848f08560eb25aec48f075906ce0cd81b296b7018c0484b5980c602e25abc223001d2d561cb83b096a70a6c1aa4b5189ba00ec0f74b4f8016003405c4b4d8442099a348c01d079915ae257859f0ad6122a1d2c3830749179e34885e71697199424d4b4996922d2c52281f514712d2e10481ff14592d265178a5503f228fa5a3c4d309d12d1626e84ae8acf167c2b3848a968728140628a14824315fc2d8409981ce048204ac095000a0262571c39d15c5106e20d849a968306641c5812b03752cc61c18b308af715ec2bb84ae967f0d9c28585a88bbb127420dc3a9077719ac3368648838706740e141a9832e126c20d81a88773006c26282cf03bd017e1dd83370771017602f800300b9176e00085dd0bb52cf624e8b3b8b762ce656b86628bfb1a242fe43c789720f1a59bc2f503e12cd6214846685470a8c1aa4b33804e048a598c35d07512cbe5668b2d80f61d8a595c0e702bd2ca6014800e964f088412348fd91fe23f42454b1b898e00a41e5461581d20d52037c1a100dd17ae30a849d0bd619ba305cb1b0c152c96291826c9647198c24e4b218982146a58fc4f90a65056627183d681d703ac0ac4b1d86f206c258dc69d0cc52c6608d8109001d04560828115001d2c5e110826c8363123c0d84b1596121272589c4e303e52c461b783b6961f0dc41db4b0783362c1a2fcc67b0bf116ce2ce85b2961b138c0f84b0b8c02199230fc6930c3d2c2656e86648cb719b432d467f833619fa583c36f03652c161b68af48cff124433f4b03833a068405c467f86fa06ca2a1c67f0a8513ce110826889e313c425184f2960312ac256853295ff128c25285328d3717a434b468180e213fc57a45458d2214142f386810a8919fe34d869d0cfd2bf656b868e95f70db41d84af986462b4a57bc307069209c257ac22104992bce32286018d261802317c6930c5d110e204844295e30a6c577c22106e60d52576c197035105de078817695d72b743224ae986ea043c1d64ae7836606bc1ba812295cb078c51f4ae3833a05040e140bf896e13a205ec0bd001202fa325c5eb0c95189e341862695c3039c00741c5833a071256fc40d08592b76349869095b7190c56cc69d0c15184e351866d0c252b5e34e869a95ab01c41264ad386d60ec2568c69b0d3a190a567c38306b6065c13a83a900ee19240d585e98bd2181a566c08100f21b5a0d8c19b022206c21d6c19b03610eae1d6832d07552b2e0cb835b03512b260cc838503752b1e1898381075513f627e834f0915) (ReplayFast.packedGroup 6 0x824492454f8aa613aa28fc925040a24b206cc01b18a902fe495834f068a06840ce88db1172153c05f89c50a3e09a44b280c104ae036436f451f91b622dc4e084d9017e0d3c1a281ef0a3e09b205fc0bf116e236c2a389c091b722dc46b893a91b3083c4ca48d784ca02fa46ac207041e253a468c4d909d522fe04086c8916f24ac10988a89147030406b47e988c60f622a7c0c911bd147e06f8b0289fb13e45a244e983f2253225cc55509d10ef612e895c84cb1554278422f8952147a05fc92b127e0cf41a7824d18aa0ef413288a9017e00741fd892e817f228c00e801b003208bc46a820911c212e44a584d30a9e02fa25cc8d111aa236c19e84790696121447282dd08621fa2132c8d318aa099410983fb134600a4244c20712a509961038265009a22b40cf81a1165207f41fd895e84cb083c1de84d3067a0d3c126834504ca07bc25c84bb091212b450e44b9946a153c2784489833e068459484bb168a25441a584850ce222da1dec33d069e09342448481068a11e424284fd11ae09a41de82070426083c25c834b090a235447088d90976136433888be897311e42448c550902121427e834f068a235c13483bd040e084c10784b9067a093447183fb1345238e471895187f6262a471c4d9069612143388955097622fe25788b798a215ba25cc34b090a00a44a984b9129d0ef61a7834511ae09a423c84810912121427e8c550696254445b83bd11c6082410288bf116a12e626c84b90ce212bc25b856e916f254445183fb116d25461a78c55068a235c136801d12a2034c4a54951834206741a7834511ae02e413647e9883a0ad43f448e391c600a400e88aa91c722dc00d895091af235c49288e311ae22b4103820903de136445f48e391a6315446b801d11c625561fd895091c7007410481f507f6268c4af84d903dd235e0d0819f1652315400d88e3114607f446b81ef09b2084c47048e387f622dc0fe895f03de136410989a2845f08bc62988e2845f08bc119895491fb23f412c825512dd23f6244848108f21214476825711f931661ad899d870a0e9a4a5c8df07f62672456c94b03ea081c456494b929607f44554c5798ae08240ff894a98af254c0fa896a98ab067c0d0800e98a708c446a4121891a0ddc0904c51859e076a627c08103553136247806b00c6122c19f81b2989719fc00f8c1c82a705340a9800e9893065c2f24c47889a1144206846a988b08941364c438a261434257457d8af215f425740d1850e013c0684c41873a124c0aa81c2987f12ac2518584987b0e740a081be9877124c0a181c09873124c0a181c2986f0e740a881be986b30ac619cb0b093530c66158c2f96161272616c49f019a17d62fa866e865f06f4120c60b093508ee120832f047530ae1b28077035530a61be85b088af102422b842297f712445fd4c1d89223072610c35904ea308260fc491183d09be20080dc84d709bc1a1826a984f044458f4c0d86ea3032612c5e7167d308e1398c21843a08f260fc10f183b0df41d6462184e6188260dc21d04ee190260cc5bd00bd305e20980ee982b0dbc3454c1386e216ca608c04103d5303e1c985ba981b043c0d64bd781e22f5a605c39715f12e8e25e8ba30a3530260f38326980f09e45e84c0586d62f12592c09b1649300e02281ea8c430d7c14b830d03960adc3108240980313040ed425f83c6097a15cc289039608e419982b897ff076c5fec4c5098216d25fdc37d0b652fe61be81b08c4318c43104bf781e210825fac1e716c52fce28a850f8a1e12ba5f8c3870b711a2e1ca868a97df0d8c2ba85a697d7022c5f54bed8a4e16ea5f5c085001d2fa614d82d88607162409283028c6f2bac2d4460f8c6e183a5f3c4dd03d92f96020826c881f103c07746598c1219625f1c08d035a0934123810d17bd2f861238bdf8982077a5eec36909fe16a25edc36d17892f66046867e97af15c416c42eb83c60baa5eac11705b12f4e020800e97a3149c2a14bcf8a2e16ca5e6c635092d2ef606d80df048e00dc5de45438a8616ea5b3cb6704712f2e1b88bc49793163c44d4bc781ea2bb208ec11d07591e8628587a0978b0e5c1db4bc3872e09b25e0c58f0b712efe1af8081034b03f40d24bbd8036016a32dc65b0d452eee26281da97730fcc2454bb7811a06ca569c395063a2b4a5dac50b11412ece01281d8976304942c48300975f12ec0ed4bad872a0c841da4bab80f6028413b81bd175303342f98610974f12ec00d81dc95c300fc5704ba581d20a9231ec0430c7913b62a784ec84cb01041324ba3895a16125d0c36f07612e7e01081dc973b190c1d44b91804a2e425cdc49303892cde1aa85698ad20a92263c045166d0f2601183c8879b131c1e64b99872a2be25cbc22906a92e5625684a50b092e4e07382cd02450f3601483cc972312ec16681de971f0a6c1804b8d89ae13ba5c5c4e303dd2e2601d805a970f006c0c04b85898a077a5c1c29b07360c025c0c47108950f5e25183d696ff0dcc57a4adf822e2b7a5bec13d01dd2dee25d81dc96f3136425d81f103de077c30381dc96ef131c0ef4b75898e07725b9c01b03b12dbe381865388aa1c02132c2650ca51a2e19083b08487090c27d868a96d30e541d94af7893617943324ae785360b5234ec4e103dd1a4e22d87028d1b03bc007452d84b214b2345c0650451)) (q (ReplayFast.packedGroup 6 0x25361b4894c85fb0a6c17e49ad838600fc0e2405786e6046404781ac80ab015402b80190359268e51f8a1304ba296202bc01700ad2666270804103dd02de01b8059000a02da4acc393115604d44ac4995802e091a309c22104ce13cc04d85230c2606f24c5c1e904d1262601d81f08c27184c60748d5873e2bba28ac51511a9261e0478246930b000c0f546858d0a2c4c0f58045089926061c08313074d25e62ea8a5c92eb0d742d3459b8b3625224b9c6230c2125c611083770a2e16d4167824892df1764532496b822e05d20a4c31f0291259627f823c92bf0d6c102495d851e29724adc037007e063a4acc6130375255e2878bb103752556300828b12a719141d44951981e2c940de494f813609b24a6cadd0c0222a42d4807109fe2dfa4a5c13f15e1250609c840e927f067c14e8aee922b02d448a492d81420e3c0de492b8c461812493c1d516b524960e2806311ed248e02281ee9243160416c491f820e0464007491b95e60ea248cc1750ce210ba48ac0b3001d244e081800e853f0a7c2b74911853a003a486c269121a09b2487ca7d146a07e45204909875a24240d9490d808207c2484c01f012524160d983ad003e2d72198c28b066124065a18a5091fb0a7c1aa48f991ca2d0247bc1c3038a00fc05d48f3801a057a477c405150523b601d81ea85830b041aa48e984fe2cc228fc48f0a3d190632583a686630d7459f86410d320cc432583a891cf0e741aa48e38c46308208ec3750239238609a81ba91bf0c6c1d548d986ea0eb246ac37303ae2336110824881a301ec068452f8a5e14c425748c9871e2eaa461c391180d082e247820a916f066c62648b587222fb20f9c04903e522c61b08bc6915b0d9462748ab871a2f02454c369035520de1bc8bb6823b123c08e47b18976077a163c36f0361036616380d88ce300a45ba465f892230a22fcc02916c9112e1c98ad915ae112a2f7c3991871112e28781bb0b1204942254569874e2bcc627454f8366312c049451f875a06cc0318b188417082c26081df0237046c0da450f872616e227cc3690c022b745768bd716a113ae1bb81170afe0b62171cad915ae06ec17185b8898f171c24d44b5811a3032244c12b1591121618883aa89030dd40d8444380c2004c25f4437825a06ea20ec5c3093a2cf4331852315b22d7c04d81bc87b7174458743bd89360d2e59c85b8868b115422142cd82820e7417e421584d209b40318bd2840b01e40d541f389c60f6c24981f3038503660748568817f04b409787c480970b9c412402f8b922c542d44011927e012c01785f901b2082c05f8049009600bc06c820b017e08142fc8041008a0d3c2408345090a085410989b1123623e4008851f04da272c22889cd04b2253a10ac215005d036606c8981041a253206cc213091100be06c88a8802313e4025834b090a17e426e8205098e08541098207136223e448d8953005e031c260820b017e2384001801100c22d140ef82cd059e24242b780e30d0e09442ef42158096237a102c205042a084c4ba420591b22602025c04b096a19ca025c3bd040a082c05f800316f612d40ef80d911520d2c242804b130e083c0fe899912e20b3c26c856f08390ef606c8205041622a405f8045007e151c47483bd11de07f447643bd817e00fc1a28045069e099c25c843711fa0ef221bc0d70dbd107625a841c8097081410580bf01b20d3c1a2819d086e135c26c84d3009609a413288e2886f081410580bf00062dec25a81df01b222a41a2834b086e0c0428784eb0a8e154c47485b71249143e1a78345008207b42a3826c886f12d41a58485059e15bc20ec50f09d5082e010841c840b036421b84d9041622c44558205116a10e446685471186147c2db88c88417036421b820b129a235426c843912b6151c28f89570b6e256221cc4b50a9d082e26c84b50416081c4ba85470a3e153c21c451f869e0d143438be50ce110e62a38989130a16dc4c34437915a25744a681f7116105260a48190883b130412281dc81b310dc493803b083a24ac06c851e886f107449681fb1255107621b841d0872014c62a44399296016221bc41d02fe062c01b803b007a22dc240848508920d3c1a2834b096a151c3398271060e10dc493843911e626e44da89ad04ba0b9c21d8828887325040ce84e911ee240421c82e710c913a612e85ef0f6110de240834f068a09c424284491232239c4878915123e248c21b825d107110761a7834508f212142748951006e00ec01c8267121e244447381ff03ea095448d890d17220ee432f8905124210c4489841d106d254605f801718a913a627480031297005c05f44e99296049419e83450696315401d84e9096a19cc27883070aa60edc194494f888220e2274cc57130213a44ae494b929613040ee8245069e0cf45de805c9297017406a80bf0076099445b4091869e0cf40cd81a10122025401082489277035400b8058926b0b34216492f86d216a2492c98903fa25ca474c98503fa25ba472cadb074d238e06f80bc91bf26041f3897891b701245c548d78c8a0e8a469c6230c8d22e656686be916f24ac49d81ff124d17e62fc895d042625aa2fcc1fd0406260225fc5f901fd12e605f892b11a6031406488e9006e22a21e5c4b50971007625f801d079502fe05f8c55003622e445b892a917324ec46b8934916f) (q (ReplayFast.packedGroup 6 0x26824d7c9af07d2266a669c93307be334658d893097e3171c5f84ccf8a0600ba1e8c36f035900d601a844107a133362938b3c980f0e142ee41a98c8a19243008add0c6a06a45a842cf859e301a48dc91b1595332e5268bf09673170c24e8b390a1d33261b78c86998f069c662cb0b093119e61b885ae88af115c33c8498998704ac1c582409983125c5848b50997f0a345b24bd585360c7c5ea4cbd86da1a2a65dc35d051a141431b8b6497c70d84576494187220ef214ec35b05390d3e0828940867b0d3c00884ff067a093220ec39308390ae61af82b895df0de45f14823871a208a4f4c35b15dd07de4f481f696772cec24d4cb98e46116c40a459188c2164265bc3670b4d32d61b281aa853b0d9414e47bf91561efa659c0090006025a577caef03552ab60818aac9963028464c469b8d362cfa56ac4f911520d2456a41638536058a271c4e3095d3296332849c942b329450a49fd94fa294410989de93e32adc4f849f786b617724f8c9f113ee27f252bc36515d929363f086a286970d2c24e4a039406295c1fd8a4c924f0dcc1248927049932be24885b497230e1c59e429d86d22012085c007053a042c5c8420393ae29541018a3e91cf0674473456986ca15a2656c51717a52df648f83ac958301c455ec35b03552ade55b8abd07c22b024fbc3df13ed2ade1f383ed156d2ca61ae8b28955b104c5be469d98221a745c7454f892219fc031854e9547163c4414a9f86b60d643b149ed8fa211543ea42c586e60b124f5c3770afa16d2064c0c914a107de5518aad03ee27b24f4ca9f13d607d44f44a9f840e07f454f44479562267217dc2fb088d32ae09282408d870e3c12046af8d8622b43574ca980f21d12653c7a7115a1d225bec29d16f908be251822e994b294406389de8d271a4c3554ca3900622b43c64913803e244a650c0191226016a64dcc9b0f912ac61ad835906ba1d92555c03d00360162164c60b0375090612081ba85830b2416041f995562ac40fc820d13d52ac64f48203153d2aae55589fd03ee2ac264bcc950e7e115439e40c9940a03244ef4c8f86920cec16e46dd992e220a01fc03f00820bf2364c6c90db9291e12c8255148d1f8631a849c8dbb323c3f082870db91b2614786c88b0312ac2518580993f0e1464ec49d0c1606f264dc3110f8932661c7832e85d70e241754c9788aa21fa5a1c47301dd24861c2832e8acb0b642b28b431241325622d845f11291b2613d82850d91324e1ac835d0db1324622d888291e700244794c8f84fa09cc367495195ae2b64110839b12a132362478836991722b45798b6497bf09340128bde8af712342bd85b098db0da43008add115216a40388c6c95fb2bf42d44c8996d62ecc0d64111822206d2643c48f03653216047810d035931f65c281df098216ba5bac00516e902e60028003017106961b081a498a330740808c7d1879313e0f588ed008a0632575caeb07490c06190805e85630db41cb8c4e8237123c1bc808f023503ae02280ea85530e6c628422d86be08b415882a90601320e51e8c81977630042d74c7f839628ba15dc357057531f6625891498f70d742d44b5d8cfe312c2a78b5d188915ae26f856a894b128c2524c79843a0d7c19a4c77809a05e263acc1d1896048a156c37d0d1108e630f8335055a08e2639c36f0d1131c61bd83548a7714ec52a4c6f801a002c05d42ed861e0bb2636c4ff049510c60788430856f0d8407a82b7116131ae2b68413054923e61c988f898d3297450d80c713cd319e56c8ad712a131962e98bda98c7313434d8bee98c30acc32044a5894a14d262fc39906da0eda587cad915ae2f04607809b161d31762028a04961f148c13844d789ae12ba31fc39d161d16961cc83da85670da415943018c7e1a642d242cd987a050418082cc98b7079c1334c5785420d5262ac0210f61314e09d840e98a32b6456b895706922542627c2210d021a7c30689508567180456e8aed05662d42626c36101fa2bb25bbc381074d1a061b4860115ba1a024a8c39312a123861c588e08d0322a434085a8805300a45bb42b78c0618c415b4c29872e0eca610c24d0492301e0108b8485ab008400f82d497eb0e5c1ed4bed86b208e204cc09917212f96136826900822d62049c0090006024a171c38d05c617fa5ebc39303752f4e1bb857f091a16d25e3c39305c52f061c981bc977b0e7c1db4bb79722006c16a4bb1821e2d146064bab86d62d525cfc523013609aa307c60f05d12e4616a8b4303b9113e2d0844e97172b5c5c58523181d2e2e1c5819915b22b5c0de82e5013618e410d826c82a305440a5800e96ff2dec022826685cb0e3428782e5037523f62cf88fc96f709b413384dd03e12dd600180ba85a30b4432f4b6586b20ea25a2cb43173e0b524abc39315b22b5c4ab4b4385aa131416c4b318b12114220fc62d0cae0ff4236841e91cf0a6c4734b29870e17041d44b1587320712587c49302aa071a581c92b046d26661cc8af8860326641804af18c0a01dc10e8623046d0b461688c1c95df2bcc1d34a1d81ee2bb24e6c0370076099a4e5c14517e90b161a482c5049109161b982d3048a06d21e7c3cf079a008c123498786e607544c3499586e607544ca43b587320ed24e2c00903d5270603c81a6937311f4043806e936b0da410249b186d22bb2309c3930c25) (ReplayFast.packedGroup 6 0x25f62ac84f092f70d6c61781aa92ef03dc0d3497591d22b6c49642d58526177201fc39b04420a6c303893f03420cf416a800f007e316a4b6c1cb0475195604486548427130427e415b800e056a101c2030426278c0fe8a448427084c0ff89d492d30c5414283aa92cf0c7c5c1496386120aa24b0c28f0755250e1ce8141063e2e3a49ec0b1187924d632584b0914f0e1c4534933824232b42ec43bb898e0eec0f2467b8cf61992498c0b1073e2c5a494c3571251121e56c8ad71592121c5f84929862e0e9a490c9210b0e096459d491d89260b9a0f2c35b03c9242e04d890a85070a0c1c88bd0922f170c48b4903872a240a48bc3911999244e1cb84f29217291c4d14907811a091a481c31d171d23fe22f8c2c886f0e4c21b48fb98ce2c8a47ac5bd179516a62f385a891770d4445d48f1803a091a130c36d04c123ae1908afa91bb171c5c844db86d6136a467c38d1679233661988b0888b117c22248c193ea23044fd42e781620b9a465cafd181d231e1c28cbe918b0c245c748c187be27fa45ec383075122ee00e824891670cec5aa426187de098457d48af985e22b2119c365046606aa19fc01d06a20cfc12448a786ba106a452c35b180d1ec61ae8c068d933314626469d8b9a25d234dc28516c919ce1dd83a68cb3126458588b08c17182c24c45af86f6145c2d7461986f62f3a2dbcc4d0cb2108a2d0c5d3152d15ae24685358ba2145c609450584420772276c517119913a62e8812089c70df40da44db863a2da2265c36b09950b661bb82d889af0f844f144d58646017a267caf315d9132e14d831d05b112c61ae898089430e4459d4487824a162422644838cca2b745f7444581ee331a20cc39917350fbe1cb8b4c87af0e7c61c43cd88e20eb201ac4cf00690ee655b83e507de0fac55c434d87ba0f8c4f9430587d227e2179c2d304950b9e1cf81c484e31a6c456425586d6080614d831d09f107961c383a683bb0bcc59541d78076193a0c0ca3714a6081c4f040e186de2f1202cc57f17a9012e1b385050b51011e5428a5304222982019c05f07620dc42e9402d922603ba014c18b00b50076016801d005212ec58d8673134e012c02c80470066233c07085b71189038600e8b1b009600a401680590066233c25d80470ce6269c1f085b71349016645d83e1133d012e00e8b1b005a00a425d8673134e26ac0238033136e16dc4de404789a613b2019c59d0ab2174a014c93d005a334a00ec02d06a20cfc00d8033003a1ec40ec802903be130402389b3135e2684025805d01aa0932025c03b12c6062c100898e808f0074014801b0f6200cc01d802d008e079406a805d12620f7c1ee8983138e062c02c4047935e270a00ec02d003a2c6c4d7834706a200cc01b803b04ce00e449488eb0096242a00ec02d06a20cfc023805d01aa24cc07083df126219c400e824c81c300b40198037007600e4023805d01aa0d4419f80e1123a2e9c132824c81c324a4499834706a2099c2d0859f08fe0d3424180e111f623c425d84af09aa134c1838451120626a447f40e1868e0d44133804b868e11fc0e385a10b3e0d34241893d097612bc26a84d3060e11442748942808f0d1c0198037007200ec01685a106a2167c1a6804711ea258c48b80e1136612ec257826712f6135412a8307009626ea070c033005a00ec4b18201131e062c0704047806600ec02383e307be075c1848201067e0d344b48961030e06020ebc33f069a03840c58187131a060618282d881c300b423b84831342335c1e683b91269011e0198347006e11fc01c803b005a0d441a6848304ce011c49e84d509a60c1c228834708fe071c49488eb128613a4485405992da07ec4cb4047868e0d4401980370076099c02885a10b3e12bc25d81d713062be436440338036016402d8351090e0cfc1a6803301c2060417380470051060624383510036016401980e1001a016c016833f069a09c45b8818b03022fac5a281d88303006c02d802d090e0d4402c803301c209c40c58181068e01bc05581e50d3a25f44c881fb12cd038649d80d300dd00ce00d805b02ca01640168351067e0d1c1a68483001e03840ee82e71276034c0f282a7194203bc0bf813b176e2dec1268c4f003a00cc4bf899303f625a2019c3d712c6237447a899b120e00cc20c844287af0f744b0897703f62632173c02d163609c64cf89bf07ba26aa0f2c351067e07640ef84c1049907760c08b7101dd00b60168cd0808f0c140f2402d8b420d44243859f06a611fc1a38477069a135c1f6802d09c615ac25784db03ba011c021803d114e0c1c13888a5115e232c46282e704ba20920eec4d707da00b427183e903ba22bc0ff88b283bb138c1a88487069a120c00d8aab03ba0f5c0c08b7101de003c5f5806f01a625f40ff896687af25fc0ff896883cb2dc40c582d8805b135c1f483ed098a130425184b105b60f5c0168047009200f445388af117a230446388a5099614d446284f504ba079422288ca83cb157c17384a10c32079226bc93d0976135a271c5a10b3e138a2cac59f09c2165231ec025172511162cf84df088a1652064c925019114d62d08351068e136c31e82670a69135e2d0859f09ad26a6173844119a9233e4d483e1119d269e46589bb07c2269a66bc99307c6263a66ac257105126be4d583df133d26864d783df07c6)))) (q (q (ReplayFast.packedGroup 6 0x146428884ae96ef2f24435494f929e06f25b8c90d080926e615981e4927726d4585893a83170e7c110837916c2062c5488915129626e40e2418b827204040c54b6986c206aa5b3c35d138d2d861bc8c84850716fc2818282921b08842a88557121a092425181de96bb178c30e4b45893a2c2459f4ad58c022b524d1c4c31855167e2f5892c8547167c15149878736319a49fc31310d90bc61cb836d04420bc457d40cb809e032a3bfcb410efd02d61108379073e067428a88fd130e14bc13689a3016a02cc5a2893e969b0a2c28d4b4588ee27e20afc93f0c0e057a5a1c38700ed2cce1b7848f0212046c1d6811f122a30241f74b2b8a46233a58fc91710812c5e1b18cce914b25ec45280c5193d2c36644828718fd2bf664b846714a52bbe138881495d71a04332481d95a6207256fc5bf113d2b6e14d82cc958730440f580450cd514d62488534957f0b4402f4abb88ce2a3255cc2810706177255bc53911b90b961c9819915b22b5c1728638840f07645dd8206955714bc5f24aa984420e6c303861311fa0cfc0f48bf2846717fc3478233125d2a966448a2e89a7134c59442e3872627a41718abc92b70d0c1ed457b86e215ea215c31d17550a7e208829e838f124c0a981c6869f195433f4023804610aa031c1b1184e0ce419b808901060d3a00bc063031e256c00b800e953b043c5568c0d0caa051c028818e879b0f3461d810d0202093a033c493081a123c0cd81c1038a26340a9834700cd0f360a18c3918760f341a08337015a0eb45a18654837304940dc401f892610641cc867f183a007c0e14a99967e09d45754661882605340838660828b04ec0a28654869f0d3c127894b037d260e4c1824f815a093a54acc3d1516093a548c39f122a06fa547ca8b073a123c0df81c5029611f432a864915012a2e0568c3695032c6458f4a7786de0e644cb43cb87320f2c33644df8b8e0e9a224c43b0a1d0b6e22484df05b5298e1708a6294df166401b4a638b32163c01b4a5b89fe2912524c35d1339291e281892e9477013c18c817a944f0dac5a94a198b8e16fc4434a078ae232da46bc387043a0d6446b49f393e62afc1f08ac293e70fb41f38aba93cb2b6456b89f285b30a6c16c4945893a2c2c4ea493b8b7e1272488cbef0d2e18d44d7489586fa12445ae47b186f2023457a430f8f620c3c189884e8f631cbc18587368ceb117444a46498caa19d4037463d820219522f8c141187a063405480ad0229153e1be854e8bbf13fc2de8bfa8a370d644e3411f801e047c0918087190d134e32486350b8a127225dc0b104d50fa658685b087bb139c55243cd835a06bc19b83cb88e2070a181c357138d0b2e1b38b3f0a162d9a132c5cd0f61082656b8ad903760c0c28742078ce2009421740a783aa2442030c03100c2177a01bca5b006e2a441658a6f07da27941ef8a77007a0fa40538a8a83170f340e140a784122a3c00d8a3a80b70a8460b4049895a146a01bc26513ca0b2c537803715160f742f88a76806f0124524803714c607ec52d403780922924523826513ca2d84061818b0092292425d801b170e2e34277805b144e29dc269803714b62a6450c8a81014e081a132ca9d0093296c5408049040f099454a4049879627941658a6f128a081c1fd83e11476281c53b8021009218f21e5c93b140e0b2c53784d915020f2c1fd8a94927700ec49d8a80948f291c51d42cb8596296a547c211151d0b2e1658a911636082451d42cb8596296c52481f5163628ea54eca4903fa296a547c02914c5291e0fa8a5a948b0df46574a17864216624c1c1c1037e11c44c14a13800e000c0af4a1180362e224ffc08517d6045462942138736088413381e70b3a0dec1098beb033e315a109c37b0b3a0e6c110833d0546084a4fdc35b083505a61ad86430c8a2b643008ac902d22bb246ac4b515dd17d623185f4916b067446a434d87ca0d3231ec01d16f108e62e188b480b30ddc02c417d82fa18f2025c5c9009508d61af8238845b08d411649f986ea2df2160c01d058119ce339849a93eb1674638464186121902483c379120d27ce5e08259181d27be48589ee8a83150454742bb86160a5c15d44ed86f613b24f7ca11142e095c50949e380f2270a48dc35b1235271e1c389c693ab0d8410249c78b8e17724e1c92d01422ea24dfc5bf115526f61b485cd06220e9a4ddc5cb197516de20485b6936f09d41d149b397822e7c60747e18fc219224d7c45f0935138e24884e2935709cc0e58aa8935309cc0f181cb1539098e1318bbe934f126c5858cb485db163c17648d7866a235a176c29705d9023e043808f001d17d62bf8ade89fb09b427e8266819f033c2fa849c934b0d344f749a3922a09b245dcc670cc50d4600e83511176091c472c549042911b647281ba87fb0ff4236842093430e0c13a8c8a933f04b422d824093370e7c05881be8c6f0e142e6850b0c6d0e9613a83a4932f07144d6851e92ab116c24d463786ba18dc1d4407786b601dc4aa8cb4932716fc2f3c5e717dd263e2e3892892eb171c4c7421384422c5c1338af50426091a267c35b099e07922e0c5c112e9264656c8ac8931f0e1c1de45b781fa16da00fc063003e2b824c6c1c513070cdc0d943d580860f52221c9b1088622a2164c2c90931109e2138b3293030c2c5bb48f9862623e24bfc03b16e1) (ReplayFast.packedGroup 6 0xdd408c81ac830f146c4064025838a0d0c0c3898c80430784012802109c5024637986810d6d004600880910679100e63386c687d32b741f4406786da019a0a7cc11029d005e00b86fc85eb236c34382f508990fbe2e1870487d7294c52181fd13c10fa65ee8ad4829f18fc4e2814e85f7149c25040b996260bea02ec6df122e1bea00bc01701722f6c02e41fb8b3a2fec24881fa879f170c3a043518b7e1d0a19fc1ed17ce13642ad42f7814220ea160c5bf108909861c982c883f70fa45bc41df8f46196442e41dd8b7e224a0e3c2f7188d06c622f88988173017405c801711d606c205cc01700ba07ec0d88c0b0bde0e5c110836d038e02e45a7869117ca0cfc15284a71602077c2a48248838f0db46058221072e2d7c1f78b7b09ba26240018b71142906c600b805d072e08841b681fb03622bec6208ad3038e098405c8b4f06a21a440ee8be516b215344e6820284c32d7c1f782ef067d071e0d8801700ba2bec5698c4103f608841b685d3080a16740ee8261122602e457f8b4703be243a0d8c01700ba07ec1cb822106da2bec0d881c7079e0b0447e851515562c9a0e3cafb03f60e5c110836d0ba610142ce826101720c9c16082c3048e30745ad41b180ba005c0fd8221083206c40e383cf016a249c4ca85530aae27f21e7c32715f5071e00b8419016606c4249839704420db42e9859d13ea312c20183eb0a32103463583cf132a071a003c0070909100e110836d09590fae2d6851117710cfe1cb822113ea0cfc29885d2867f0e5c110836d089e0d542998549067d09865af8261142907ee00884b9012313fc04841c7880e11ac1f540c98582091a05ec34901de2d5a05bc9df14a207f4520405d8806005c02e80bd0732124c05b80c880cf0e642f78c41064e0ec202ec403002e019c02e836d0d1623b44808a51148207ec0fa81ff14be28d453e832318a9053e31f8985038d02de05b85ef00b9016e0a7805a8dcb245c40f46c990e61f6c66187428beb17d426044ad960a12b412446b9801a001c63781c689532a1452181ff14a50fae2548a6907d6277a348c22106da2f84582416182c227444ec817313c118560cf86148beb127c3318ad90bea2d0440d8827122220ba2fac5f50f65182e305892c89831ca439389930e59023e12684c1048d01be007808f00dd17d63db87af12221c5200bc01710f5165e26b884e8adf088461044d793aa1e12268c45d0d91005e2e380168993170c4424017802e21ea259c48d0be9005e00b86fc814f029c1234017802e12cc65242938526271a259c60112bd12c613f88bc802f005c3c942db88062a0a0b7c14309260b6c0b744ad80422d6a1e4c3c909910fb635c8c4d0dc90f7e25683ed07be135a1f6ca7507da2772256ca6714da0f9c4ed4325864a0c3c4b744ab86f2003c047810d036912a62038a7a890f2e54522430f890e0c3c4304487861e1ccc18b8848890b0a9425581f088eb0e1c331866f178e192c26f445188e62e02209c46b1519005e00b86fc88230e1c4c743ad870e0e44411434793e6230210ac5570495061e23a806e827b10442b7411f801a104c5dc411b851e121206cc86701770d5c4c04043828e04f201ec51715e9005e2cd8017007a21ec021811d033612743318ad9125a164439d883b1986181c433404387261274337864b0085015e15089f48087214c494873a807b2d8402b8c1d020219fc043800f002e21ec24e866315b22f0401e809b030e019a01ec487008600f4033c4031429015e00b887b086a224c5c8849d0cc619943378add0c962b5c287869d18f629242af84b3178e134200bc7cd002e015c620849306f2066c206848f023a042408d8067132e22dc1d6811f15c20d1c021848b08a20fcc25684a90b2d015e43d8c410926005c06c80bb00ae06c410a873b112619fc038808702a6070404d888b051e23fa10ac21506ba0e1c2ee849d04fe19bc32584b1105908561ae83870d22177205dcc410926085405d885c842b0c942d185d514ca1cbc189884881b321ec6208017054e0c9406c88e9189606c410a49158cbe291428b85d891d30a9c19285d514ca0c5c185873481b30a9c2d185d50a42299454d831701b102ee60e867f189631d40058087036202ea10ac2a70926085460e867f18ea002c04380bb829a02ea10ac21506ae0e1c24e89c70cde09fc32589290e5108561ab8387093a271c332866f04fe2b743258bef12521cb20d8c493073e07140e1814d122902ee05d81c0802f005c29b8b7c802f2d841bc80170f921f5c1c3849d167a199433785230c5e192c0d887b5044223a43ed8491183a19fc60f85170b6a03c408082150f7615c41cd82bb0f8923a61478b28836309fc47489c70fb60d5c60f87ba802f310461c818b06fe005c43d81b110a6307c44941b1893a19bc32583570bba137c13f830b1059005e2d185d518720dfc5b08c3b0286124c1bc81b1171e1984574810f181a11cc0438017001e114c0218b3107792e3e44585a30a422a6c2ba8852827b04f40074b8d8b7e1c225c4c5bf0fb52e1e2df85c30e0d03662ba873c80cf046c033404981b22e9452284a700910b4602f839505a20c9a16fc1dd054614bc134400b8016000c09141d18b86226a074c00d01d22e5a0e7c1cf03a22d7209bc13705be00025c1cb3515192df620285d91505057e022815e96f3)) (q (ReplayFast.packedGroup 6 0x188c6114029882601a40148b45108900a60348029002e1f92034c509082600a403480cc84071c8c22f881083af005c36b40cd802e245c24e866515ba075c2cf80b70926101c24e86690be609dc03d80cc83af1c1c59f86d480d301a441d41c78da22d1437f40e5893e199430080e4829f1b3461286f28247048c3b289450fdd048e30089b50ec503ae3b1893b103103964568c250d8102e603d8ca880d300a4209850901d601a405c80e5092629dc2c840e5802e071c37e40b986de005c091839909262c540e18c41120a039423980b88247005c0a7406988a603ac01480170826053c2498509162a2dd41cc86b906de066c00b8997124a23dc48283d100d211dc09182c31741053e0a781c78b3e1ea460d87ce829f1b4461286fe829b1b5c38482710d7d03ae01480170826129a072ca7b151a290c52985510e4d02de3ec8b3f0f55019e0a787da806b1fcc661871e805302dc01485090826039401a806706d61a243d787b5038e075a033c0eb00cd00d607280290a12104c01a814c829f2cfc3d6414d8f9a31cc62f84a681cb127c3328add0c0200a428484010a6e030c20983a1086a0e5426d8b11029a019c3b78199115a1ecc242892f136222a45a88c6d07f20fec58d85e501ca2aca0a6cc410f9a127c37c8662805300a405bc4610e7500a601485090802104c24f86670bfa083414c806706d61ed41cc84930832070c1d88125029e0c2410180b718ee1caa033c49f0cce17f43da8399092626b40e1814d024a019c53b8ba10caa1304184817707a1019e3b7806709090a662848413080200a410683911676148c3e68399092610644d681eb04ae080e2ac80d30405085610a80de841b127c01a81d70cc62b641c983bd17ae162409280eb038e0474235844d14f62c4c2ac84a8838f127c3318ad917ae2f04018839316760ef4266866515ba18043958cc3024e14043b340eb83ae06dc24f866515ba17d40758c8d038d075e3968cc3105d071e59f872319861f7a075c49f0cc62b645eb8bc100620e4c59d83bd099a199456e86010e561dbc09385010f6500d61c7812b0e7500a6620802908a610a41c8834b167a12742c485230cc600d42308718806b2b645e08bd7024a11340ac890a805314242008029006a03ac62087cc81d70e545d08ad3093e198c1c78c9d06de2b5c4f28c0f14a216b42918559091e32344858a550cda2a940eb820d13ad00d6284803515a6310406dc7b90e96233438b40358052104c24f86630d860e3c64e819915ae0b844a089e5181e148c12d890b11b6293c44980350ca21e4c24f86650c02198c1b489b1198218e4071855f055e0a62014c5091882100429b80c301d6127c6208ad30f6a0e545d0866315b22f0404d81c714f6294406d80dd011202345b58029146a07d452041c7893e310456987b50cc62b645eb812515ae143c2c4839517420dbc2ab85590816236c17a81c708d611c4084866d084e075c1ef440b860e0d2414a808d04990a566448b4881d7127c3328add0c02104c28483a1086a03ac18e876f090a065c45687b318da330449789b111522c6c27f807107f2280c2f280e5852a105c2b080e5081618a2075c7b5093e1994300866315ae14241ca84130726143c4ab82090b120a6c07588db0ede1134623848508d611ec23887b3198231b44d88571163610c23d9c72d119a2082242c49f0cca18044568485119a1f723d7ca8d00be11ac3abc11d064d071e46d81c68803100420985d284af294453f825714811ca665980d68e4f095c5444413882614243428429093a198c2e885a50df21f32214c4610e55104e34285090ba210a42848685082617442d28a8d08d615ac24f86650c02198c37c871b8f521c56456874a8df3279452e44138a121a142e884130853124432f866d08522a32209c5090d0a127c33286010ba2104c2b586f88803100454140cd819a026c58a42d185a22c4235dc6bb115a1b42385c70b00f201ec3ab470b917e1aca37dc07916591be63b588ad0fc51a164488917107512b6256883c816f304405b467b82ce19ea037cb5700dd001e00180068b97171c66544df870e137a2e2c5c51571140e2e5850285eb0bd434246df88aa126a1ddc395144d00ee21a8a62805300ec014412f871a04ba17cc5c7077503ae17c80ea807b0dec01e46cf802e223a064cafb04420e5c19e836d019111b61c2846c83530da40d4445788b6115a176c381137904be09782ec8b5316fc2d446b78b9a229a01fc373007d16d61bd85170b691a461ad89208d0f0d7433945098a120b262e3887a82570b2409588668a07140c63d46618522237a284c661107514065a8855f115224bc03f80750a0214245ae466190f61cec24e83c38cde192c2504263802e098a1e0c3c307822d72179c915011a0bcc27145ad88d6294a298c05b0ca90eae1d588c50fd9146e07180608a232b1c3e244dd90c62cfc3f844d9893a1994300866315b225dc50e807f065a32740dd812700c1094e129863889730c4c0f244ad922e225a0d6c21d0359129e406889304e21e4a250c27b11bd113e1c1844e890b1c6c456870a889f09d45b24407922e202a1d2c9a11019098e37c8b450d9d0786040844482a70d641d2411986ba2a62012c4930cc200940448083049e054c0e040258926198408c898302a6093c01241ad86ca065c14b82628233) (q (ReplayFast.packedGroup 6 0x16e24e816b02ae016c3318ad9168221bc337864b006a05b446387f70cca2b743318ad9168221bc281866f0c9600a41bc8221011a241c57a8873092205cc122891482e70e144948ad9168221220b6c03500b6198c56c8b4110c1016e0ab8035093a00a402d866282d700a401a815702d612740b6866315b2109a047c39b03360de4110808d0f620a8c04784fc82db0e140cd805b0c86198c49489af02e60de4554816d10a905ce1c2869b101905b60cd837904421ec4554820b120d05ae01a887a80b72b5c2878589181e148c56c8bd7024a2f0404d89b3073605ac15481e718ce3114195833b123e016c32a82b1036905ae1cd848f15b22b5c63389b3067608940f38b190a6206d20b4c879148e21f20b0c35b02c205a44ce85ff02da26420b0cacb06b605a40b9899c82af00d40b0815702cf171c264415782c200d40ab816705be1c6c300864502d61d243a287470ea20e0465f416b8f9212e43e241678f9a00a41cd8157006a058406185d9093a04f414d8167024219bc32586650c021764128823514ba0c240b581a7133a0d641488760834f1d6c144878a82d722b40f284d90ff9059e331851d152e059c184895682cf19bc325816705c21d94524875a82cf19bc325866515ba180414e88ad133a2004523880482af00d40b0802902ae059c2ec8329034d059e2ec832506e612741948a650cc62b5c56c82211782059c4d9809b00e2091c50880d682af00a401a859b02c217644a3815682c300d401481b1064e05ac2de8a1904d605842e388610586328a0b0c4ed007a145c2d78619098a123419e830f05a615e4297855d01aa11ac0b0416b8f9a05ac0d8803505bd05ae0b587cc834f326c532416b805200d40d8832702d600f4038832f195a0cf40b385910935059e331866515b22f1c3008bd702ce069c3c0433d88d61184530432f805200f404584ed170a16d42398471091a1274331846b089505ae01485d514ca12743318ad915ae2f5c4d9816d02ce05ac5468a2112fe279a193c1b1006a0ca216fc86710f620343c9836511f10ae6331841915b21e342448780836306c43e6426b8b8e1f220d8c029006a06c413582b905920aa416f42b9806a0b2401481b1006a0cac13582b905bf105c3c942b995ae2b641cd8c6717ae143c4d98227024a16240f4829f8afa0a7c62189eb17a60ac6235845084d716741cd822106f600f4109808b010a02bc007861500b508d61548662836300a401a81b11432129a0d8ca190baa251c4a481578c0e04f61958a650632160a01ac7cd00520ac41cb8b110b7a00d40ab811d0279055e1cb8327174104f62c88cc310cd03365888bd90ba500d609e8199006a00a41cb82b117420c2458885bd15a603340ab88930776086c0d8845f0406225c42a8393093a141c11a86648363214c10d867f00e2126c332880d06be187c4488507051208f20abc39701f2079c0ab80af04ce09ac1a48227060e164c299413d806a00a41cb82b11622168c2e940cd95a608840664035806a1f32064c22101920332084c1cb0f5903e61b78cc90212195201ac2b100522fd41cb8b110b7a00d407c843103621b2207cc029072e2c442de833d17ea2e84184836f15a60ae42908c89036221741c985bd0052126c1de8b3b065e198c33385890a46026c63385fd04d60d2411381e9027a12bc44c80f902f6013406e80d70aae15641e44035872e2c442de8ba105be10c419380c90b22126c3328add167e00d2064c08d019110c61cb875717410fee2a8826a85bf0e5c5d08b110b7a0dbc56982b905be164424d866515ba2cfc3f6891106c616a4285881085bf023416f42b995a60e5c588836f191a3324084865503ce02bc135854d05290ac615c82b1005210c423b83fa8833198c3328ad90c022d0420c447791ea00a2222c5bd180910c65fa889285730ae43e644298a46262a15cc429082600a41cb88fb093a198c3328ad916821df456b850f0b122b645eb81250442086c1c981990552240c18482b8846b18bc30f8234857318bc30f879f0ec61ddc2838235851208d415c442980520e5c24e86630cca2b6456b8c670c022d045eb850f044222c445681250b121f9c48187f288271e4c3e6802905620cf420b8ad90826109e5a08866883322b43f944178bfe22b4406441380520cf41cb8ad915ae319c15489b3044e0c740f48413135e129c44585d10af5104e3328601081722c445687ec867b0e5c11088bb135e222c2b58892856316fc1588028806b00d43d442b18b46129c3c982b10f990b7e1108b27067a023c00e82de880f170c3eb43bb983a16741b7819b072a0eec30a8c748803170c3cf43fb8b862282167c45d0bcd03062e883710b5e145c12682cf0491002e00580cd0446030432780d687f3170c4214029805220ea1b4c76300f21112170c5070f410b0e2618b40855f09cc63f42999032172440b40698b8616fc450402980d200a4106c5c3112103361b7808d120e2f7c1e8406980d200a42df85bd019a1422095c27315c90336168889280db2c441ca832700bd01ae1b8859d09260e640ce840d09d212342d985b1091614341f9806b00da18fc59b40698e76142401485bf019a01a43e640cd8b4a224a034c391005216fc2de850911261e4c03485910cb204ac26d885280d30dc4274856b091a214c40685b311620d8404084ff0c0a) (ReplayFast.packedGroup 6 0x1e140b480b1115e084c3fd40978732116c00f849b0cc6199c56b85fd1156057c43781c50162266c0d88125142623cc04b80d7009a05e403383091165071624d866315ae08e4455882482bf057c3c9845b09361994300819d115e22c40e282e713362b4c23f82f10fd9071624d866315ae08e4569881e82bf1e7c22d849b0cca18044588ad310b504f6074819d0016007c09e88810f1222bc24e89170ffe199441a8601073e02c4173899b044222c423f826702be213209ec0e90016007c09e889b093a245c3328601107206c440488ad0f2106c61cc822100cd04f644689170f3612743328601033a22bc458881d05ce266c569847f05e21faa074c17302aa1f3206dc45b02aa2b4c06d40e78b3a19fc62580e9010605444cd40c99546218200cc39d038a06fc238801880d702fc3e2858f1455019e0588b7f133500665458a8f0296195432680d7003206ba01cc87d167e1fea005c06b003e002c01c8c910936198c3328ad715ba019c058899b110622ac064867f1896020c0a88860819306d42ea84dd151a2a3c2334067803e01ac005808d00730e5c588806701620b9c4cd84710cda2c1c0738655007201141fd80dc80cf0e5c1ed80c9111e116c24d866515ba0554033400b803e01ac0058c91036206d443b859b0936198c56b88ab10c204f4074c67f010630741be849103360e745458655163227e4074850d090d04f62ea8a8d08ce047409e41b597b232342ea8aba8363007c005808d90ee05543e4400b80d6007c005888f08b6126c3318ad71156219c0468c730b4a0dbc00f8ad31516322407c846715fa28dc4068231150e154c11781ef052905f659f880c811b0e645d08c73011a20dc64683d108e22c540e180a915c205f400c82148017223c22d800b08b6126c3328add0cc62b5c0aa88ab0f8a0e541ed806680173234005846702ba02fc512400b811a0f44646839515a6002c5d04173803e223a0b0c783168a1d620aac393133d047e45587c480d7007c035849d0cc62b5c44780eb9156219a03dc07b12aa199430088ad0816328c12a881880f72bbc44f406b8f2612743328601116221ec569885280b7190c1198b64806b0d6c1c28161093619cc33d824080530a2463f401f80b6007c0b3805b005200d424982e7002e007c2de806b06e22ef2035c5bd05322e1c03d8c730a3a101404a8a0f0a0e2ed202dc01f00b601ac2e3873680d7016c00f81b10051016e00f82c901d6089c01a801f0b7a047c0358c7302aa1afc3cb845f0932016c3344155915a0784302805b0e01047e2de8c730b7e2e343d188ad00b61812075c227002e00d400f85bd18e616fc075806b0dae0da440840eb802e206200fc73b003e237429180eb023e089c00b8029006a0e7c44a411f823e007c5a6811f003e00a401a8227002e06d424e866f0c962d3420885cb0b120e7c0aa828f0755047e00f8227002e1274337864b0dae0d640b940eb803e089c00b811f0415007e0e380eb006a007c43d40eb81d6089c00b809503ae08d403d8c5c846b089c00b880c83af089c0eb8227093a199430088ad0d7d071e075822700c903ae07580350052047c11381c7003e005c1cf8861119e148c44a41c7802e124c0e38203968a224a0e3c6d71006127433385fd073e29dc5d081c304060c24092804f02f103ae0758227002e00a45fa81c681d7089c075414d8d6222c436540eb802e1274332860101d62d1445687a281d703ac0a641238246053208fcc41006901ae2e8859d09260674246806b1826143408f4227806a124c17380288417082c1ac849d0cca19bc300864b115a137c189878084171274337864b0ec612e43fb41c7985e328a0dac49d0cde206449a87f683632fd41a8418786b2301a0abc28712d900d639d8157059200d20abc157005200d42de8bcb00d105b62e1881682af00a45fa81dd0069016e2f980d080ab16fc40c4035893a1f3402a803516fa015401a805b0cc6005c014815700cb174c477405b80b6015401a8017012a101437d8a0480b7015401a8b7d006a016c0328663002e00a40abcad7181e148c1cb889480cb005c0e3405b8cca180401a80170d75015624e805b033600d400b80290cca19a43378add0be6192c02a816d00ce12441be867f12120194363859b02ae1f24288828b0f59055e0d380d102ae1e9a0b6c02900aa199456e803517ea005c0334055806a05b402d818700a9069e1cd8b52830f19fc1be801709222424032866315b22d0401481a70362005c42f880d0516061a0d8c67f06fa12444848065130d069e56c8b41130e1bc202ac03502da17543318ad916822b5c02d802917ae2f04607850f024a026c2918589034e219c32e813d03ce0dd402a8c68834f19bc3258035002e098c64981738636137a0b6c05b006a00a4331801702da0e5c633822515ae143c2c48ad917ae04941b782b1121105b61cb8c67044a0dbc00b848f1211016e24e8035002e00a4332860100b61abc0b68ca712be1d4a0b6cbf50e2a03aa02dc66f0c96198c56c8035002e0254014841302da0e140de817300b60ae20b9cab10baa0ea450480c5029905b601a84130cca180400b8ca280b7198c56b8c0f0a46143c2c48ad917ae04945e0809b0cba07a41cd823518ce0cac113829e806b016c01a82c882d72fdc271405b80b61f320abc4110f4902ae05580af001d))))) (q (q (q (ReplayFast.packedGroup 6 0x116c263866f0c96013c046819b0c0e2f6425086610dc10236032845b098e19943318ad70742023411c845b0b3a176409084671392181c3b780911079023622d84c70cca0e8403dc5d90f3e04840488896809f116c263866f0c961674027819b0c0e2f6425086e2809f116c263866f0c96013c250831b05f21dba032c70317b201943f08661063607943cc4065874232b428b8c97098e19bc325804f05e6325c250831b05f21db2027c59d0c0e00fc23c8970808f001c00f888f08b6011c384838706ba0c6c3394047911e116c0aa83a1036a131c337864b070e2cec291804706360e1c0f283a706ba1dc44988754808f0f0c263400b800e002c022c49d0cde192c18d8960803301c41fb816a8017001c00f800b008a1ba422d89750b1e0554263866f0c96199430088490f76011c3f6840b089e1ddc00c881e808f0e840da87770c760be2022c85900170d5c18b83870ce6116c44740078016001c027849d0cd217cc06888028017001c02285d9003e223c023845b001601ec48a400b808a002c0324045803e001c447849d0cc62b5c4558047008a2454430801f011a223c24886190a2e0de422d801f0cfe312c60e808700462cd40a88a6b126e29ec5438a53144a0fd457b8559087a2a140ff8a7303e6290a022c0070baa007c447845b0089013e00580070ded011e023801f000e223c22d85d90089011e00f800b000e223c22d849b0cce17f433286010b3602340ce86f7008a17541bd8597195a119c53d8a530ab22a1402384a9009e1414194404f809e09f4108817b0ed203dc419404588d22a32003c00b003e0114447845b000e10142348a7a800f007c447800708b6174432f807b9706307202ec8ab0de1001e0038893168a2032003c01f111e116c074805d00ca2bec5ed822107320dbc0cd80b51666119c49c8a7b06aa154448982ef000e243202ec0e90dfa007c447845b0936198c56b88ab10ce224c569839917420c24447845b0936199c2fe805d103e013c51d817901e204941e5405d88b6126c3318ad7072216ec24d866515ba214c1b180cf0b4d0116005807b02e6017402280970f26116c24d866315ae22ac61887f708b6126c6188665012218044e080f1128a0dc43f68811063a04f204bc45b0936198c56b88ab0cca1afc30083710b3a116c32c88ad0d961b3418e829b11ce024436984e90afe2f4c16b84fb1641024632b860108b6102407b89771892023e1fb842080f7002c0b9845b0936198c56b88ab00ba007c047807b02c205cc02e8ad308b6126c3328123184a1e8a03dc45b0936198c56b88ab127630c403d87f8811f126c3328601029e03940a686b104aa1b6202ec173016e0174047879308b6125c33485f30cca18043318ad700f2081419685bb0a462d7c04d80ca811f05cc05b845b092e198c56b88ab011e21bc48b882c811f05cc05b809100ba023c3cf89170ed5023e22d84970cca180403c89c1128a25dc078808f0dca216a047c31d05b215fc256405d88b6125c3318ad711560174376845b0856023a048c17308b6125c3318ad71156199405b836d012e033404880f901b61e0a07cc4970cc62b5c455893b0f01033606680f9127621c448b882e81f321bc48b8766819b1bbc48b86da812f02dc6328173016e033404b40cf892e199c2fe86690c36013c13e8a3b0632033c15a825d042d033622d8497019a1dbc48b88a105061e7a066c6650c02198c56b820512760cb42dd88a10a4e211204bc45b092e19941b680970856033435e86c1162e1ad204bc45b092e199407c87090402025a07cc6bd122e1aca06dc66315ae22ac49d8872819b196434086ea816f05cc22d84970cc62b5c455804507320f6c05b878110e624ec37840b7808a0e641ed817315a6116c04b87931276077a04bc45b011f1afc32c86e8808b007c447845b0936198c56b88ab02aa1f1400f80db111d002e00f8045001621dc22d84970cc62b5c455885e8017011404b800b003e0234545887910ee116c24b86630cca2b5c56e8239106202c44cd808f02960d3c01c404d851225b2022c09706de002c00f804d019a02dc24e89170cc6199c56b85fd008a116c455882505ce266c5aa8471024a0c240bb866c808b245c1b7883905ce266c5aa84710cda17ec02284bb1656219205bc0cd10de0e3405b889a819b2a2c00c80f9019a2c7a07cc88d019b116c07c80cd08ce2a342e9867f183a0eec04182290486247c243401981620062026c04d093a198c56c8ad7024e055408f4127803e1f545a0886c816f116c051c58f077901361b7801f019a013424e86630cca2b6456b861f01462f1456985d30cfe01c405b87ad0a0e1eec0848289047502de1b78bc5181e26cc0f481e701f22bf42338c950a7214f454384391509028e48b8b1f02aa1ed2026c0cd06de007c0518bc516aa2b4c1848c890d06174c24d8c1d0cc6199c0788ad915ae17f40bd804d024e1f4c4d9818103ce03e423340a3803e02dc33f80710146049e0aa87d681471f4c409883f0d0606641c9821d12821b0c64c849b1676162409281270252028c33285290a560964481861f10ae0d7c63c82370ac6073a05bc51d02be116c0aa849b161202da0afc813113a142c2d040cd872a033209ec57f17d1025e09e80e90016025c22d849b0cc62b5c455885f08b6126c3328add0cc62b5c43c82391062) (ReplayFast.packedGroup 6 0x7a0f7c385052227da0a2c29b06ea043c6068145029507961ae845503c30a142c341df870a198c3328ad90c022b240de8acb157a03ec079806083af2be41a0832306d62ec20e7c1bd012f00c404b8aec82632b645e38ac9037a27a42678131039d07561fa85e4839f004c03041cd961630aa0e3c599006e07162c78848838715b41524025804a214a0d9c5c310b506be2df885c83271e3c61a8806805b09e40164025836a00944cc887a830311543cb414f8b1e1e020a1c0070e6d046e45587308227001c1e740e98b1e172a012c02510a501ae003872e805b149c2838542804b00b408d802501d20602012c02500d6007a074c0e9015b210401d882c80d7053c0a181b300a6044c229876f00d60632042c8ad0e4101ae18482f8805b046c1d0819300d6059c035802d17b20e8404281c30bb21e7c09082390f2e1a8c31a849708a611540d9879a810b2f640e0835b0b8a001c3a0406b8b8e00b45ec851706ee0e0c0da80ad0f260d6c042402d8b8e01ac1d2802c80d7171c1d081af038a176409081c7004a01ac003873f192e119c39985990b1e2b120e3ca9f0b8a1e7a0e2c1af03870d6c2e28890835f06bc003801f0e461c4c39f827501ce04743998599192e119c2c78ab483270e8450c83a10baa09ec52e408580e206ac4f48601061219940428453098d0216042808b129606440c9805102050706003870e836b001c39d402d8f262ba46068089010600b20d9c14f0226053c0a18053031d06be00389a10e3d0606003872a823720ec42986fd0b8e06cc367827f035e0e0c0da8c1f023609fc1c187930302222a08dc0590bba12741ad866f0f02192c08d41b5836609fc0d7801707422df46568afc8367171c0d781b3183e06d20dfc45d102106ce2e3827f070606ca0dac793159e20320d9c0070e460d642ee41af835e1bf20d8c0070d5506be1d08a1904fe0e844bc418188aa27ea0bdc58f1156196c1a241798b1e0d2a0bbc5c7168505be2e7835b05a905ae558841a82d3058428e8aa682c30dbc644415d83b612940ae415f80a60614346415d98022ebc2ad415b852e078c47081350c1d0556026892b035502f62328190815b092c12681d50686088c4a581c3037e11ec05681030179054635082ea8183174402f895b0181053e61d8aad049d00b64a5847308e2070c0e08341015a00b4127412386ca190c3228ad90c022f045eb8abd15da00c403e8073024505362e884d482972edc0c64105854204142074137987e197a091c0f3026d036e10e844f11a62fb2035c49100d62a2c06d812280430df42488bfd004103a618f80e8827b05bc61d412f886607bc183412d843a09d4319862f0c46191411e85df02a504a61ce82cc806b088401a410d821a06ba074c39d15b501fe2ec812280eb0a14645400184f60d6c1c383a901d2190c3228647157a2b2c56c8ad70c3601d403f8bd7037a303c28780e3006214ac294825b04ba178c000833505ca158c30e85e1039a0c542728218806b24f401a41038206044c007412789222ba45fc812397f62e8c32f4107891a0d841bd8be3035603c4038842d0b562bd207cc1d5001d03de2858b3f11c61a5207ac373155103a61c385ff0c0227944a940e5915a17fc1c389630ad1036e1ba88d9020e19540d9404795b2190c188804681a3020458188ac819f096c17240cd84ea0c2c14b88d68197032c29f853a8197150452c40bf858a308205bc03b0e65015e110839b00ad02d64f883b91349026628d8bc0812f038c221406d8ba201b2048c5d105590236112800e808f0d641c189b6800f011c2e38006808f02340238167000d023603380070b7a31cc00f8007008e0234048816d0802331445640918122019e00f8007008e019c046c45b03a1019e0e88067080d01ae5458a8f0152147c5408b190672022432a8151081d011e023887b000e07742de82d0808f011c00382c9000e16940ee4047800e011c164404f8986328a023c01f000e013c0ee8097003e011c003406583962802023c45b03ba16f404684e909b6119c02380bf0b3201ac51584370b1e0194306408d8f260dc42de840b0bfe18143018ad90c56188c31884370f5a1eec1b2808101ea04bc3e2839507660424184808c812f220c2de88150faa1e6c45680810bfe18143018ad90c4618c45a0886d072a0d941b884db0766216418481cb01ea023615b82bf066615c411f84ff0cf101ee2df87a2809f007c003804f011a01ec2de8619091a16bc2b8851717f602443c6887f01ee115a048c0070b7a317a046c5bd18be220a03dc0070b7a317c50c404f809e007c44780070b7a1864246801f192e1f34033c12d04c1013e0ee8006808f0dac0ae815b05360c7404c4045844a069a01ac39f00cd002e1b9822111e222d2003c007008a001c0b9845b098e19bc32583870d3620340058007003e011c027803508b625d42c7807b17b21bc203dc03508b625d42c786ed08b625d42c784c70cca0234337864b070e2cec291815500f619843e18931105501ee22d89750b1e131c332808d0cc62b5c1d0823900f5023665680658f02024443440358e0601945ec87e1011a127446e89170cc6148c04b8ad9126200d43bf874e806b00d40f283130f81025e41484b90ed9023643584b90f3101961d08cad0a2e24fc64b82f905e61e6a027c0470b3a002c003801f00ca)) (q (ReplayFast.packedGroup 6 0x16c025803104a9012e02583a1006200e400d81b500b21eb43e28381193615a202dc23f006300c4030805b009606d401c84810f460a1431b4031809601841ac8031036a00e408b83770afe04845e98549012e114c0394097870a246421783090ce2267464782dd0c860d0456c894e80e70d640f0406180b606d401c84810ec5016e02d80730095016e02581b50072120402d8059063e018202dc05b0fee256440a405b8096016c039c38500e9016e15381b5007212cc231804b06b60e14240841502ca17ac56481bd00b6065404b405b836a00e42598818809706d401c848118161e340da8c0b115e200a018c039036a012c18f8117006212041c2805900e6016c34d864515ba03cc22987a3140e246202dc039054e06d424080310096016418f8073156210541288165014a039424d84531142065402d40e59562199430080e480e71d8c030cab1070a0a9c0da8117082a0594030849b08a624642b888190b4e06540a2868e80c32ac41c286630cca2b643008ac9037a025c40c404b80620e140a482a7036a00e4240841504a205940308ab100e61a6c321864515b2180456e81230452012c4dd88e10f31048e05280e580b62282039c031054e06d401c848100c22ac41c28149082a059440c85eb00e62b240de8453032a025c3b14061836a00e4605806080e7126c3318ad901c900c624e8039036a302c01880591006199456e8130806306d460580390292200c240849d0cc62b64018877b11c21e22018c6650c02198c56c8415054e06d40b2836503562bb403e8073024606f40dd803101c612fa0a4c2a7036a00e4240841504a2059423184b3029205d41c28ab1030e06344dd81950f3e016e1c2805b028b05144c84195836a045c30086090c8a1a64223869d061208520c6c415114205940528794830f2ac41c284150bd62b240de8819199e1d843fa809715e60bb20bac1b50072120460584b3082a200c4438367167e1a3c34b85e9054e06d46058ad902ca1e1409181bb028b2b640e7412387162182025c783009621ba030c5d9024100e601c81e8808706540c68453195500e60da8061030e03fc01c83850086048c43681450dbe21a20a2c66f0c961a6c3fb4123870a06d460f8123026a0c441004123911e010e0da8c1f153a010c2298309042d00e60da8061030e03fc60f8c0b00721b74441849b0cc6199456c8add024500e60da8061030e2a74229849b0cca2b7460f8c0b007104c659f88868247238426e40e581ca1fda07fc31f02890186030880c81cb238440a406183d21e4c0728061070a0d940da80ff049621a207fc25d00c10396030838506ca09440da816501ca115412e8123050a0ea2072c8a503be126a030c0e500c206d443d8377064605d2030c0610f2503ee45283850261018607d8251054e06d40b28061112e02964528385051a32fc48d86430c8a2b643008ac9037a32d401880e300fa01cc07f80a50bda17da030c0fb00c2117412c425d914a0e14128813104b717fc4564259870a0d6424d86730cc60c2423a82a910dd0186128806081f706d4605887a81e70d642c3828d0f3d01864528385051a32fc48d86430c8a03ec0798ad90c022b240de806119690396406801b01ca1d4c0728255803609c43ed40e581ca1e4a125c285063e0aa45ce40e5836a09c46058887010203941718872830f061c37e424597ae01845e04187836a061c60f880d048730c43c9418183021e6a0f8c2431029061e0c3824503e22d144434245830e07c4401424388aa204211fc01b0f5907c660581b4830f006c0c386c70dae0a1431b86fe830f07c41478239030e206211cc28f04c907c61d0801b03e108562b88918840311b41ae821483e31f6c3e487ad06621b1a0f4c01b0f99068622a888a82eb1744614417182e208040f841038536272c081804583420112046c99b027e04e449e80b1073e014c04640ef816209ba00dc39f036a08e414d814112860c7c4e58b6303d230e45718c3d08f602cc081818d01de2a4400d843302e908e61cf81b5187208e211dc6df081219f211cc88f0076219a0fac1f514a5021600f80850e2108a63ce88e10f050806270844c83eb290c25483eb03ea2e9c51b40b788b602da0e6c1cd093102d64f880b507720d34182408d811a2dea0ebc27d1385051e3318ad7023d011e02388e080cf019c11a814706d6075c1008239064608a456f83b1113e0d043cd84f9194908060a6820083af019c11a81470472053426a85bd113e20540eb82710f3508e611a820080cf20ec0128147046a019c1b5868b0b3200dc48b8b7680cf0e84033873e846b051c00f8323107600943e684d50b7a2e6459189e514962f1c433423391921d8a118c3910059022622e889680872ab40878c0d0106022432a804300a20632117c5bf10e508662df8898840b151402541f385f61f2a0d4c5cd06b60e0c227805b0c8a06a456c8601039e2b220a3c88f10f6171c102887b1076051c1c7879304f627da0a3c01f045207cc2cf801f021e2ab437e8a9d181a114c32a821900a2051c184818c845312d4367422786e60d74332866f0c820fa2111c21d04e6097a10cc38f042f1a1c339821586b2203a0a4c11708c605220b5c38f02d609d44064213893619bc325844f071e1a443ae420b80a6003a102c0250f990806003873e83ff0a0440541f3983e) (q (ReplayFast.packedGroup 6 0xe40318075005a016c43d402d90c21fdc439802d105901d649e886100ee21ca016c391005a16944374063870e018c03a880c80c700e4031879280b730f45458141064202a4082820b0be1016601c804900c600ec1c6805900b601fc44180390092227c40a88410b4a00b444d407f910601dc44f405b8072012400d885900b6205202cc38d003601fc3af87730f3a1db402c802d0f1216943cc405980b21db203fc91d0f350126231804880ef02342d280ee80b70e34185856880b31e6c0cb80cd10290126206813c8073222c02c8049004a00e403b888f0bde175400d85210dfa016c4438b4d103101de03b8024807300e402c854f1876223c61e8455092e198c56b80ea80930f5c447804900e601de22a85e7112501ce00d8852809300e402c83d7111e102422a801b0092195c5a54049873e06742ce8c1d0922312c33f8c5106fa03c40808909084608942b883550cbe2914472804880b715d454d4059911600e402c807300b6006c290804f004a006c406889310f615d41b78c89135501ce02c8039009e0f3460e8c4b0cfe04040418a95049e252c33586dd106203244a04059911620340398039009e009400d80590a420e842ea821d04ea0e0c4498575023203dc16589cf0459016603983a10072013c012801b183a19fc03f80f100e2039c02c886680e700e402dc04f1075016610e827506ae0c2c0968153057619142b8861f12ca2912027c2e7133602c4238847d027e04e432a8649021a003a01cc0730bde0164027803900b621d2039c04f007222240d0819280b705dc4084039809e00e438040598f2e013e01c8793009e016462686010cca1b7c44785ef10f5016602c801b0bde212a02cc01b0dce214400d8455186a1f9a027c7930072013c07e8315099d013e1c3801b009e01dc3f6404f80361ba2023c66f0c9625a201cc0391115010e4558ad1017500e601c80250f2631341b08c630c02191433286df008e010c2f7805900b6227a023c025070e0c541d34039807201cc023804f185e3132039c03907ae24f4058808d008601cc0478c4d0c02191405d8864811f006c42840738dbe19943008ac101ad00e61eb893d00721e42030c01b0eed016e2f785a503e22104118889a80b317bc24b86650c022efc404404f803617bc42c4047808e012e07e840908aa065c24b86630cca11bc3008657011e0692023c01b004a266c49e812502f6211a021c0430096011c6208876808f006c02387fb075a217c0d6883080970f5c43b4047804a0f5c42640438036212c22a84970cca1fec3008bbe80731154019c4970cc62b5c455877c80630dc4345401b807206d42408033054e006c0128031115e1d4a018c2a7006200ce019811d007100ce153801b008600cc41d81b502ca2034449804704e21e32023c1a90f25010e153801b10760e3c0da8039022e019c21a802506d60c8c02384530096010c0c880510216058c5db404b806600e40da801b10760b1c025879300c209c4384404b8b3e1b5a023c1b506460dac01c801b10760e3c08b8241024a052c1a083b080670a9c00d883b071e00e403381b50afe2f4c02c84ff00661204023804b089e09d406d864303922b644b588e1061215a43c0404b836a0164430804f11c1011e153801b00ce06d401c805912b21fda019c1b5007213a419184eb068200ca01cc2a70036009402580390f5a2d143ed403980720a9c00d8067086a20ec0da805b00e6025c0c081f108aa1b7407f804710d1025e039805b054e006c41d838f009600e403381b509360904332866f026a2b7432580970f2e1e8c3b181e50f19025e07f84dd089e1fda039c05b00960a9c00d8067086a20ec0398b6f08aa1b742e0889880e7006c41d805b093632c433786f70c96113c36b405b854e006c0338459054e06d400d883b071e00e403384350482049409a8097021e2e643c0404b854e006c012804b007206d460f875280970a9c00d8067086a00e40da8c1f0302012c41d849b0cde192c02d844f0f09016e01c81b5183e1d72025c01b007206d460f82a700ce20ec1c7805b072a0a6c21a8181036a0c8c025849a80b710d40c08241026a1e0201cc2a70036019c21a8025107601cc4f6849b0cde192c3d6844f0f920a9c00d8067086a009403989ed0936199430080390f5a295c07881b506d60c8c04b805b05360e5426585650b02248c17f405b854e006c0338435004a01cc02d4039854e006c0338435004a01cc4f6849b0cde192c41d8039089e1f24153801b00ce10d4012807313da20ec0da814d03e501ce153801b00ce116403982a7003620ec1c78067086a06d424d82410cca19bc09286010c96295c22780f1012e21ea039c073054e006c41d81a300ce10d40f880a502d621ea052c2a70036019c21a81f109361994300883b071e09040928073036a025c07889b1101d01ce153801b00ce068415381b500e6006c033849b0cca180452b80f1086a20ec1c78241024a025c337864b089e21ea04bc323017901ce153801b1076068c0338435036a07c4039814d0426200a039c2a7036a006c033843503e201cc41d838f0936198c04b843503e21fec0ff89fa812f0c7c14d839512ad01ce153801b00ce20ec1c78241026a1fca030c9a31259016e4f681470935012e4ab866280730a9c018c01b004a1eb200dc031036a00e400d84810ea6) (ReplayFast.packedGroup 6 0x16f450c8c731622001c02f8b89072a0d44191822f058e025c0d78161026a086402a81cb08aa00d40c18a22806b28a4601817f03ed00362e3800d009e16f45fd850d0cbe001c01a80e1086a125439b800997f2307c004400d8b7a038450c4009897a12440cd85850ace0fcc004800d069d013e2de80e102cd00d62de80e1009e171c0a14029800e000439d402781262212009c3610cca318433740018002004c0108221072e23ec01340138042000412880a50186127433186650cde2b64300864b005225440098bc718b221ea009cbd710c22af45658013013100a60108027806a1f32000c685004202940008221006a009c1b68bf5072e127433186650d02319c3ed40278042000401a80a5093a198c3328601004e00a40448021044209440528c6712a20cdc340888701f621ca044c7db129a1eea014c66f0c96199433180a5004200d4110802918ce0cdc340889280531f244dc87da804f00f40388abd10f500060138021005202940008089197a1f34429886712b20162044c83b072221ec4498853044e1272000c0210182009c41d8021005202940cb87cd000221ea013c0a50042009c04480a9197a0d8424e866315b22b5c3e688671076303c0678bc081530d8424e86650cde192c43d8387074e0acc44940898042029428b80c100420dec1b08197093a198c332866f0c02192c0d58aed00e2093410d887b070e0e9c1558638804f0084013836d197a16942f7839907620c2405540278112175454180a9188230f41ea80d314f2279c1f083e707ca29c45498a8d1636009c1e3842516d902261538021011202a624e866f0c96036443d40898a2e0dec5718c41187a2a2c0a0839d08f611c405485b5011204bc0948c3f02be04544ff80df031e10945718c3d08e20f54069861912fa0f7a055c83b1126223c43389bf0b1e0a5c0a840a580421e4c25a885300421e4c58e80a5059e222a052c0210f262f64449403f863e00fa04bcb1106862352049cb1710f900be1ae84d3156e00ba047c31f0205023622a823a81130d2405f408386ca034203bc4350191011e1bc804680eb0e241114067886a08d202bc19f00ad003e115800e80b30a9c033404d81da070a003c165000d011e0cd81fa8057173c16a4029806a0092010c80d001f00841388021186200ac3848029004230c40158047001e0b1c00d83710ba212345ff80950dd22b340e58a0c80570084014800f003600ac1388047003601d402c8365008e003c00d80770642013443981cb055e28f442283af1716096a026c1cb009901de02f85d103960abc5178a31108a083c186821116aa274c4398a390676014c030854d01562f0a03ac85d0ba22fd452e8273107501361b885d1190500860238021001d00ae5b58bb30bf207640ed8b73040e00ac00184a30fd100a6014804d09e2174c54984e704e22282014c04d001e006c01485f903b22ebc0ed8b73040e000c251846307b2174c1a340298036011c00782c7009a01d4278802880eb1dd43bc828900ed01360238059001e006c1b8848d17fe214c27881cb1472139c0268a3707c628cc0ac8b48809b0e4c2298463093609041de889b0cc604d4220886f14660c840ac820880530b1c0e5879f05120f72010c2c70f25003e406888b0036003c01082cf112500865a2885c801f0134023800f00360dc401485d100ea19fc0708bad0a9e024c0f5808300420bdc50d4021803600843dd81090f6a025c3e240838dd219fc2e88371183a2eb45fd84ff00e203c407086e30c421bc203ac04700521744026809500722822014c89100ea006c010802910a501d612186fd009b020c023808d182a0134229800f0036215422c86750fa201d41c9819906be22644348b3f0a160a5c34788cb15b218e4291821b043a20f41cb8bc304d2026c05781b902e101d60238089009a006c1b885d11902117403a88548113011c046804d00360224283808f08ba035c42a408f809a02240468c1d189619fc080865500a2141c461845d107a02ac137408d915e1e5c041c45d009901ce3a784550e990136026807306be142c2d4404d809a224a03ac1cb14790136023801b06e201345fa85d100be32040668075017a0abc3b74075817a1dda026c01b00ea3074078867f00e2023c0268083112d01d604680a5018601d43c940a5811a030c00d80a4811b003c0588c1d0cfe03c4038808c8163003c00d80b10f75035e0e5828902d1033660e8189151901362838bcd0c4a013205ec081134d02c63a987d118662efa03ac49b0cca18046268075112d029642d80750eed025e0f18aa0808f21ec4068203008e0d641428c06811f020c42a4047808e307433f807101e22fe4007808d8fa2020e1df845d169618b432b83fc80ff120c36f407d870e19ca03bc4e70409018609d810480b71a7c306866500b6126a023c87b008e22bc40640478ec60184023849c80eb126c17d866315b22f5c332860114ae32d403e80e315b20912031cad915ae016e2248bd680b3003c3e6402b80562ebc1ef4039965e22e2007c00f00b200e41638bf90baa0b6a02cc05b00b2003c00d87ed128a1b5a02dc76300b322bc3c9404980861e02016c35b0525003e024802d0072018c4338c3d1516050402d80a9020a04540078053031e114c61288028093016401c8049111d016601688ab0d3e2b740be402d80b2)))) (q (q (ReplayFast.packedGroup 6 0xe1c0154025800e1cec012800300420db403380c30d9e00ec345886680d300ec2cc8037029e012c434406780f20094001802106da0004367868b01150096041887b0006019c01287e100d1020e03c800300021bf203dc003128a1e1a03cc003005206c2025c0030095019e001802900cd01d600181790e8d01ce001807301461d1a033c0670f99017e001805e80b7000c02d406d86c6000c331866515ae018c56e85bb0b7216a42d3858d0b1613d42b9861680cf20ec03386fc80d30d5c2584015813a027c001849d0cca0e4c0cc8357083601f401580c5018e14b433b85db143e087c1e281d3066a0aac00a402b86ae00aa033c0030b3d0196001801b0d9e1bc409a831108d901161b9831f008a023c14d8ae7139603e202fcb1d00410166001878d128a1bda02ac57114b60ffa00fc003003e005c01040518006008438e8c350e19013e1f686f480730084355403580061272011c6810f0100364ea8782801300a4001c2c9041a0024006802309d2000c2228025036a307c02c883b00ce16f403689ed0ea6065c0e684990cca1eb403c85af0a2e15c426d87c5067e1f4413e81e30812107c0ea8aae8047003400480030f762fd4012400d801200342748445036a307c19180031076019c1b885bd0112008c28b83b30686093403881d68047015413b81f10c1500360018852801316f401181af000700340b3800d022600d4004867f00e2000c00685bd007205b45ed8c7307f2075c20340398b7a0024070835f006a002433f80710b7a2fec27f800306e200341db83f90732087413b8407047a25cc4964009801a100400485bd006a000c006803917b605b201cc9d50c0618c4302862300f20d8414381cb0106055c11b84ff0666304c33c848d0ae20af407e8896801300342008003006a0dc400685bd07f227542ff860115b218ac332892d080e17bc1da81d1175a0c2450b8099006e126414b838903c60022001c00d00060fba01ac069001b0b240068bf503b9003616480030b7a003401a80390ad614d42d786cf0ae21dbc027883c8073022401a87e5054e003401c8371161900e601a87e500061c2c04a800d06e20a9c2de8c8100c900d60068371000e022400185bd007215ac29a85af0d9e15c402880030d9e005c2de8c5f175a017c4ea803480bf17fc3008ad90cca24b44f684988073003400380890072017c00f80910e32232465c860a80bf00342de803917f6197c1b882a70112000c1638c1d0a9e2eb461f81ed00be27bc0c2854b142900e60018095001a0dc42de82a71902022434480390172042413e8a0a807308cc496860d0c02000c01c405593c608ca006c2c1000e0d44153807506de00342de8c5f19122eb402a822f158626a203ac00d0b7a317c044807b00aa09f40e5836115e230aa006c007011216f45c48351125a028430686110c02189c0068055185601d403d822f06de2eb2006c0030b7a0db43678bad001a08ba045c03b0de1022600186fc8103123c088403980722da2036c0030d8d014e1ab8315051e0e8a004c43b05d1000e2de8009059201b402980030365014e00182c9001216f40368053003e16f400482c900da017c00181af179603041808053012620ec3f6812b109101b6602805880a7002442c40038006306416440038102044c2de8081011201b41648321012e17bc5e58371054e0edc1a1837f080e100404c83f903c602940548c7d000a000c029808b114502a604c829706c206641fc8247049201c428c8b690bfe2b640de80a917ce234406588908153094c51f40a5854e16f464082af02d902662e1886e812f00240e8408980d20206044801f01120b2415385bd060207745fa80c10102024e17a81ed012e118c09b4081859207741b885bd054e2fd40608c811692024c04c876f0fca072c0408a2f145a28d450081fd01aa274a04cc2c70cbe30fc25b4093859207741b885bd054e03046408b4901120abc049809903ea06fc2468c130aaa151c12b409988c61d8c26888108127030416381bf0125025e4768c110e5207aa049c37117ea03046408301058e197c5fd8c1d187e144c0c2818903da13bc0fc40898012001c39f82c900122b7c1b882a70b7a0c045fa80c1190202b4157881481070d84040850702a901b65ec8126801306d42e18008806b1d4c00687808013002401a85bd00da2eb41b8806880db002401d886e809f11542db40358012059a006c30d00190026164800917ea001c16485bd009e00ec117400985920024060803480a310d464b87130b6e1cf201ac2c90012001c01a8cbd06a100d62de82c9004606bc1648009006a16f421a822f00be02b4184800c806b16f462f8b88801316f41648023000e0022011c4d50369002616480090b7a00d4180872f0e261c8c011872a806b00d416485a506e210d42de805f061232042cc80ad006e071402882af001a1fda028c109145e09cc3d64035859216f401a804f86020d4201ac5bd035e015421a815d055e02b2011c1cb04e60874041400d871e056a004c009022600240068bd90b7a049a004c5bd001a2fec32f84350046169455f806d0a1a0022011c5c70286008c0db800d0b7a2fec286865f086a002624a80088047171c0a185c70f92003460e81011896093c2de8bf90cfe18f40288c1f0cbe0df40118bfb086a30fc06e846507a6155405a400d801a) (ReplayFast.packedGroup 6 0x1c00d81b50002005c03c80251816001400680110eaa1d240048cad070e01ca008c003000e06d403c8959003600940008005002203d43c0400d800e06d403c8003003600946058005001a1d543a48009070e01d2006c005000606d403c8959001a21bc0a78b38801b001c0da8003004a0e6c14d831f12ae2c8a004c59d00ae0112003c0030052009c0038003004201e400b800906da007a004c003185e0024003800c804f001c035401f8d16071a006c84f12be1ba2004c007000a1dda003c003005200340048027000d002600f8009004a000c010836d002601e401586810d3e22ac4a2800300420db434586f08057000c4a28708803f007c00189450df9007e01c80090baa0014001895d0d7d002600180290011001e002800708b61c4a004c0090369001e003801f0e210026004800d00f200ac0018021002e16641b88025006e08841cb859d08a6001401a80110cca0d54300804d17b6041c034402b806200260018029001a0024015803306ae0c3c26f86450c0202dc017403380f2000c021800500a60122015c0090286000c0108079002e007603b8a6e8013002400e8013001a009e0b98003086a2514349401d801a01e4001802106f6004c012802b003a123403e848d070e0094110837b0736000c2ec85b10b662cf42bb842916f1007600189450ca5004e0028792801b0024006400f800a1d4a006c003003a003c00680130936199430088b1004e00cc025803d0d5500ce001849b0cc62b5c3568735186a22ac3678724804f000c24d86650c0222c4337864b0cc62b5c0028047004e0acc17c805102361b3a013c7390e6a0c2c17c40138026000c24d86650c0200ba009c01d001e004c001849b0cc62b5c00289bf0f01004e00287a2801b0014001802100f2004c24d86630cca2b5c30088ab004e012c00686f2804f000c03c80130936198c56b88ab0cca009c15982f910c1009e00180790936198c56b88ab10e5004e03c8003000a00ca007c01d001e004c01d802680970094001836d15d6126a01dc361004a000c01d85a9093613fc332860111622da403886ab160a00f661a87228077000c24d86650c0222c43a14027807a004e013800f803a00ec0098003093619bc325800f0055004e001849b00061bdc1c380130e1100ee00e803b000a00e43d1828f0d6d0076001801d009e012c01e804f800601e4027849b0cc62b5c4558053928a1bc2027c0030042005c2cc803780f200140a78036808f1a9c05d86a4803b000c00e80470097126c3328601116225143554047803a00f600281c0803b00940018021003a23ac001894500060084012849b0cca18045b48071007a00ac1c389fb05221c12015c00500b100760128003004223ac01d800300420074246804706f60014012802b00fa1e7a023c003000a1274332860109ad00ee00286be807300143c6401d800600741ab8066803b000c24d86650c020074017c007000a01e43678084803b0074002801f00d1007600e81b5004f000c01288eb00410076002800309361994300804f00f6012c3c24005800e0012007c38700a5001639d8039000a003c01280030042062c03c802f003a0e1c001834b0b1e00ec3e3401d804e003c01280030042062c017822106f200743de803b851e2d9a00ec19b003900be017800f070e00940018021031601e41a5858f0f8900be013859d004a000c010818b0336181c3dc4027801e0a3c181401d821e0c7c573801d034d003e01280030042062c03c800f003300ec3e24015800629343df400f80060084012818b182a1f22002c039001e001401380790006256411c8872801f00141d0802700f2016c32b862d000625640cc800f004a094424e88dd0b96327c33184cd0b16027c04e8ad900c62f5c099843f08de13dc00a8018800b009c0018025000a14dc03c8959005e01e41c9800312b20094128887310c21274605806d109100be5fa8860804f000c010802504420e6c47d400580f2016c32b862d000625640cc80050742009c437802f00562ce446e8c9f093a16342c58525013e02743318ad900c62f5c099843f08de21cc00cc0790006008448a88490afe00644344027800a00941cd80030042088446e8b25193d001603c800312b2030c0108017004a00144378b39083a032200cc0030782006402a808c800b0e4c0018025182a12741a586630b122b645eb812512ce212c012800300420e4c60a8c9d013608841cd8079093a198c58781e703320d2c56c8bd7087e11bc1f880270922015c255800500dd00e600486ab00720094023805d18161ba202ec079004a000c010818b03361b1c37b86e90e1225641ae8ccf0de203d43824047807200940018021031601e4363837912b21bc41cd8047091e020403080870956079c309404780061c0403f87088073000c0148047004a000c0da8021007216740cd8003004201e402e866300be24cc374405f80061b7c32984c70de901760128ad700ba181c37440478012011c35580250006008401cc18b0071011e023805f0d55011e02382a70d56000c1be8491004a01f401040478bb2011c03c86a880fb145c2b785b480bb000c02e4039800600d43318039004a0e5c00182210805011e32f82a7187e000c38086df0cc62b5c01c802500060884023839b00b901e6001802100021b3a012c0251075019e18a807c8057)) (q (ReplayFast.packedGroup 3 0x6d403c8003003600941b98009002a001400686810d3e047a006c00f000b000c003801b036a00940028015001201e41b989590046016a004c1b500f200340048011003200560018007003606d40128c0b0b3600fa008c007036a01e40018001003600946058959002221841ad88a500c9004607a8353007d00260068011036a002403c8015070e007c0b780e910dd007e00181b50002002400a807901d21b1200ac007036a01e40128c0b0029004600181b500f22564004886f001a004400181ee8023001c0da8079000625640128c0b10c200260128003000e006c11081b518160dcc00485d7128e25240d3400d8006) (q (ReplayFast.packedGroup 2 0x145429784f304da0104059800d00260024038897a801308841b980a7001500060068387036a01e4001817900260034041802d000e000c00d81b5004a08840008017000a0e7c004886e801b000c003801b036a009460580010442005c002839f0012007403c400986e6239c0a0831f1286165417e4005800e) (ReplayFast.packedGroup 0 0x18025000e006c1b98221000a06741cf88fd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19684 : (runProg 6 (evenMask 217) (s19684,get4 s19684 0) p19684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h80 h84 h88 h100 h102 h103 h112 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u36 := (R (R (R (R (R Z5765 u39 39) u60 60) u100 100) u103 103) u124 124)
  have u38 := (R (R (R (R (R Z5793 u39 39) u60 60) u102 102) u103 103) u124 124)
  have u48 := (R (R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u40 := (R u48 (R u38 (R u36 Z2041 36) 38) 48)
  have u46 := (R u48 (R u45 (R u38 Z2331 38) 45) 48)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s19684 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5460,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z998 20),(R (R Z6932 u16 16) u80 80),(R u20 Z998 20),(R u20 Z998 20)⟩,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u112 112),Z3452⟩,⟨⟨(R u38 Z267 38),Z5739,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1210,(R (R (R Z7466 u16 16) u40 40) u80 80),Z1210,Z1210⟩,(R u109 Z2321 109),Z3827⟩,⟨⟨Z486,Z6162,Z486,Z486⟩,Z1409,(R u38 Z2742 38),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨Z600,(R Z6470 u88 88),Z600,Z600⟩,(R u29 Z1554 29),(R Z2993 u124 124),(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z7201 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2158 u46 46),Z3530⟩,⟨⟨Z308,(R (R Z5869 u60 60) u124 124),Z308,Z308⟩,⟨(R u93 Z1292 93),Z7500,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3883⟩,⟨⟨Z507,Z6282,Z507,Z507⟩,Z1445,(R Z2786 u102 102),Z4960⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6544,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1606,(R u109 (R u93 Z3151 93) 109),Z5188⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5574 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,(R (R (R Z7415 u16 16) u40 40) u80 80),Z1121,Z1121⟩,Z2209,Z3613⟩,⟨⟨(R Z352 u103 103),Z6012,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z7776,Z1335,Z1335⟩,(R u113 Z2555 113),Z4766⟩,⟨⟨Z544,(R (R Z6334 u16 16) u80 80),Z544,Z544⟩,(R u93 Z1489 93),Z2858,(R (R Z5051 u60 60) u124 124)⟩,⟨⟨(R Z772 u80 80),(R Z6606 u40 40),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u38 Z1729 38),(R u63 Z3268 63),Z5252⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5660 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R (R Z7437 u16 16) u80 80),Z1187,Z1187⟩,(R u48 (R u36 Z2260 36) 48),Z3756⟩,⟨⟨Z406,Z6078,Z406,Z406⟩,Z1360,(R u113 Z2616 113),Z4822⟩,⟨⟨Z563,Z6412,Z563,Z563⟩,(R u29 Z1506 29),(R u49 Z2901 49),Z5098⟩,⟨⟨(R Z934 u81 81),(R (R Z6786 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u36 Z1822 36),Z3323,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5482 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1002 20),(R (R Z6945 u16 16) u80 80),(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u45 Z2084 45),Z3458⟩,⟨⟨Z284,(R (R Z5817 u39 39) u103 103),Z284,Z284⟩,⟨(R u20 Z1214 20),(R (R Z7470 u16 16) u80 80),(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u109 Z2326 109),Z3861⟩,⟨⟨Z492,Z6210,Z492,Z492⟩,Z1413,(R u38 Z2751 38),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨Z607,(R Z6490 u88 88),Z607,Z607⟩,(R u29 Z1564 29),Z2999,Z5142⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5526,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1091 u81 81),Z7313,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2178,Z3545⟩,⟨⟨Z328,(R (R Z5970 u16 16) u80 80),Z328,Z328⟩,⟨Z1309,(R Z7509 u88 88),Z1309,Z1309⟩,(R u113 Z2511 113),(R (R Z4743 u39 39) u103 103)⟩,⟨⟨Z517,(R (R Z6300 u16 16) u80 80),Z517,Z517⟩,(R (R Z1464 u84 84) u124 124),(R u63 Z2802 63),Z4972⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6568,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1630 u16 16),(R (R Z3182 u46 46) u61 61),(R (R Z5214 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5595 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R (R Z7421 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2237,Z3618⟩,⟨⟨Z365,Z6022,Z365,Z365⟩,Z1344,Z2574,Z4799⟩,⟨⟨Z548,(R (R Z6348 u16 16) u80 80),Z548,Z548⟩,(R u93 Z1493 93),Z2868,Z5062⟩,⟨⟨Z883,Z6650,Z883,Z883⟩,(R (R (R Z1760 u97 97) u100 100) u102 102),(R u48 Z3278 48),(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5690 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z7445 u16 16) u40 40) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3761⟩,⟨⟨(R u65 Z440 65),(R (R Z6110 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1381,(R (R Z2675 u100 100) u124 124),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨Z569,Z6424,Z569,Z569⟩,(R u29 Z1510 29),(R u113 Z2928 113),Z5104⟩,⟨⟨Z980,Z6799,Z980,Z980⟩,(R u36 Z1832 36),Z3337,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5491 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1007 20),(R (R Z7069 u16 16) u80 80),(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u109 Z2121 109),Z3464⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u20 Z1219 20),(R (R Z7477 u16 16) u80 80),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u109 Z2365 109),Z3874⟩,⟨⟨Z498,(R Z6246 u88 88),Z498,Z498⟩,(R u20 Z1418 20),Z2769,Z4915⟩,⟨⟨(R Z614 u80 80),(R Z6504 u40 40),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u63 (R u29 Z1568 29) 63),(R Z3023 u60 60),(R (R Z5166 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5534 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1108,(R (R Z7400 u16 16) u80 80),Z1108,Z1108⟩,Z2187,Z3566⟩,⟨⟨Z334,(R Z5982 u88 88),Z334,Z334⟩,⟨Z1322,Z7612,Z1322,Z1322⟩,(R u49 Z2525 49),Z4753⟩,⟨⟨Z524,(R (R Z6312 u16 16) u80 80),Z524,Z524⟩,(R u29 Z1474 29),Z2820,Z4991⟩,⟨⟨(R Z720 u80 80),Z6578,(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R Z1653 u80 80) u88 88),Z3207,(R (R Z5227 u39 39) u103 103)⟩⟩,⟨⟨⟨Z172,(R (R Z5626 u39 39) u103 103),Z172,Z172⟩,⟨Z1148,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),Z1148,Z1148⟩,Z2241,Z3651⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z6034,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,Z1349,(R u49 Z2591 49),(R (R Z4805 u39 39) u103 103)⟩,⟨⟨Z555,Z6362,Z555,Z555⟩,(R u93 Z1497 93),Z2874,Z5069⟩,⟨⟨Z901,(R (R Z6749 u16 16) u80 80),Z901,Z901⟩,(R (R Z1791 u33 33) u39 39),Z3305,(R (R Z5295 u60 60) u124 124)⟩⟩,⟨⟨⟨Z247,Z5703,Z247,Z247⟩,⟨Z1200,(R (R Z7452 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2313 109),Z3767⟩,⟨⟨Z459,(R Z6124 u88 88),Z459,Z459⟩,Z1389,(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z4846 u60 60) u124 124)⟩,⟨⟨Z580,Z6442,Z580,Z580⟩,(R u93 Z1530 93),Z2946,Z5113⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6841,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1871,Z3390,Z5443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z5506 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1011 20),(R (R Z7080 u16 16) u80 80),(R u20 Z1011 20),(R u20 Z1011 20)⟩,Z2151,Z3506⟩,⟨⟨(R Z299 u102 102),(R (R Z5850 u60 60) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1278 u17 17),(R (R Z7484 u16 16) u80 80),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R u48 (R (R (R (R Z2457 u16 16) u40 40) u46 46) u47 47) 48),Z3879⟩,⟨⟨Z502,Z6266,Z502,Z502⟩,(R u20 Z1427 20),Z2778,(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6526,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1582 93),(R (R Z3048 u124 124) u127 127),Z5179⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5560 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1117,(R (R Z7405 u16 16) u80 80),Z1117,Z1117⟩,Z2198,Z3589⟩,⟨⟨(R Z348 u103 103),(R Z5998 u40 40),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1329,Z7735,Z1329,Z1329⟩,(R u113 Z2551 113),Z4757⟩,⟨⟨Z539,(R (R Z6324 u16 16) u80 80),Z539,Z539⟩,(R u93 Z1485 93),Z2844,Z5010⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6594,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R (R Z1657 u80 80) u88 88),(R u63 (R (R Z3234 u47 47) u61 61) 63),(R (R Z5239 u39 39) u103 103)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5640 u60 60) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1158,(R (R (R Z7430 u16 16) u80 80) u88 88),Z1158,Z1158⟩,(R u48 (R u36 Z2247 36) 48),Z3715⟩,⟨⟨(R Z402 u88 88),Z6058,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1356,(R u113 Z2605 113),Z4811⟩,⟨⟨Z559,Z6394,Z559,Z559⟩,(R u29 Z1502 29),Z2883,Z5090⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6782 u16 16) u80 80),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R (R Z1815 u97 97) u100 100),(R (R (R Z3315 u112 112) u124 124) u127 127),Z5308⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z5728 u39 39) u103 103),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1205,(R (R Z7460 u16 16) u80 80),Z1205,Z1205⟩,(R u109 Z2317 109),Z3821⟩,⟨⟨Z475,Z6146,Z475,Z475⟩,Z1400,(R u113 Z2708 113),Z4857⟩,⟨⟨(R Z590 u16 16),(R Z6458 u88 88),(R Z590 u16 16),(R Z590 u16 16)⟩,(R u93 Z1534 93),Z2979,Z5125⟩,⟨⟨(R u20 Z993 20),Z6850,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u38 Z1934 38),Z3417,Z5452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5461 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z999 20),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u20 Z999 20),(R u20 Z999 20)⟩,(R (R (R (R Z2078 u100 100) u102 102) u103 103) u112 112),Z3454⟩,⟨⟨Z275,(R (R Z5740 u60 60) u124 124),Z275,Z275⟩,⟨Z1211,(R (R (R Z7467 u16 16) u40 40) u80 80),Z1211,Z1211⟩,(R u109 Z2323 109),Z3830⟩,⟨⟨Z488,Z6164,Z488,Z488⟩,Z1410,(R u38 Z2748 38),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨Z601,(R Z6472 u88 88),Z601,Z601⟩,(R u29 Z1555 29),(R Z2995 u124 124),Z5136⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5521,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2159 u46 46),Z3531⟩,⟨⟨Z314,Z5954,Z314,Z314⟩,⟨(R u93 Z1293 93),(R Z7505 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2506 113),Z3885⟩,⟨⟨Z509,Z6286,Z509,Z509⟩,Z1451,Z2787,(R (R Z4963 u60 60) u124 124)⟩,⟨⟨Z671,Z6546,Z671,Z671⟩,(R Z1627 u16 16),Z3158,(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5581 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1131,(R (R Z7416 u16 16) u80 80),Z1131,Z1131⟩,(R Z2212 u47 47),Z3614⟩,⟨⟨Z353,Z6014,Z353,Z353⟩,⟨Z1336,Z7786,Z1336,Z1336⟩,(R u113 Z2556 113),Z4769⟩,⟨⟨Z545,(R (R Z6336 u16 16) u80 80),Z545,Z545⟩,(R u93 Z1490 93),(R Z2864 u40 40),(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R Z773 u80 80),(R Z6608 u40 40),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u38 Z1730 38),(R u63 (R u48 Z3272 48) 63),Z5254⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5661,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R (R Z7442 u16 16) u80 80),Z1192,Z1192⟩,Z2272,Z3758⟩,⟨⟨(R u1 Z408 1),Z6082,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1370,(R u113 Z2617 113),(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z564,Z6416,Z564,Z564⟩,(R u29 Z1507 29),(R u49 Z2908 49),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u20 Z941 20),(R (R Z6787 u16 16) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,(R u36 Z1826 36),Z3325,(R (R Z5423 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5484 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),(R Z6947 u88 88),(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R Z2107 u33 33),Z3460⟩,⟨⟨Z285,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z285,Z285⟩,⟨Z1215,(R (R Z7472 u16 16) u80 80),Z1215,Z1215⟩,(R u109 Z2328 109),Z3866⟩,⟨⟨Z495,(R (R Z6236 u16 16) u80 80),Z495,Z495⟩,Z1414,(R u38 Z2754 38),Z4907⟩,⟨⟨Z611,Z6494,Z611,Z611⟩,(R u29 Z1565 29),(R u63 Z3011 63),Z5144⟩⟩,⟨⟨⟨Z87,Z5528,Z87,Z87⟩,⟨Z1095,Z7381,Z1095,Z1095⟩,Z2182,Z3559⟩,⟨⟨Z329,Z5974,Z329,Z329⟩,⟨Z1310,Z7546,Z1310,Z1310⟩,(R u113 Z2512 113),(R (R Z4748 u60 60) u124 124)⟩,⟨⟨Z518,(R (R (R Z6302 u16 16) u80 80) u88 88),Z518,Z518⟩,(R (R Z1465 u84 84) u124 124),(R u63 Z2805 63),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z6572 u40 40),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R Z1631 u16 16),Z3195,Z5218⟩⟩,⟨⟨⟨Z139,(R (R Z5600 u39 39) u103 103),Z139,Z139⟩,⟨(R Z1144 u88 88),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2238,Z3619⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z6024,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1345,(R u49 Z2579 49),Z4800⟩,⟨⟨Z550,Z6350,Z550,Z550⟩,(R u93 Z1494 93),Z2869,(R (R Z5065 u39 39) u103 103)⟩,⟨⟨(R u20 Z894 20),Z6658,(R u20 Z894 20),(R u20 Z894 20)⟩,(R (R (R Z1761 u97 97) u100 100) u102 102),Z3279,(R (R Z5288 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5694,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R (R Z7446 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3762⟩,⟨⟨(R u65 Z446 65),(R (R Z6112 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1382,(R (R Z2676 u84 84) u124 124),Z4836⟩,⟨⟨Z573,Z6426,Z573,Z573⟩,(R u93 Z1527 93),(R u113 Z2933 113),(R (R Z5107 u39 39) u103 103)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6811,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u36 Z1833 36),Z3339,Z5437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5495,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1008 20),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u109 Z2122 109),Z3465⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1221,(R (R Z7478 u16 16) u80 80),Z1221,Z1221⟩,(R u109 Z2421 109),Z3875⟩,⟨⟨Z499,Z6254,Z499,Z499⟩,Z1419,Z2771,(R (R Z4918 u60 60) u124 124)⟩,⟨⟨(R Z616 u80 80),Z6508,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u63 (R u29 Z1569 29) 63),Z3045,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5535,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z7402 u16 16) u80 80),Z1111,Z1111⟩,Z2188,Z3568⟩,⟨⟨Z340,(R Z5984 u88 88),Z340,Z340⟩,⟨Z1323,(R Z7651 u88 88),Z1323,Z1323⟩,(R u49 Z2527 49),Z4754⟩,⟨⟨Z525,(R (R Z6316 u16 16) u80 80),Z525,Z525⟩,(R u29 Z1477 29),(R (R Z2834 u103 103) u127 127),(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R Z721 u80 80),Z6580,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1654 u88 88),Z3208,Z5228⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z178,Z178⟩,⟨Z1151,(R (R (R Z7427 u16 16) u80 80) u88 88),Z1151,Z1151⟩,Z2242,Z3672⟩,⟨⟨Z386,(R (R Z6042 u16 16) u80 80),Z386,Z386⟩,Z1353,(R u113 Z2602 113),Z4806⟩,⟨⟨Z556,Z6378,Z556,Z556⟩,(R u93 Z1498 93),Z2877,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z903,(R (R Z6779 u16 16) u80 80),Z903,Z903⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z3311 u112 112) u124 124) u127 127),Z5299⟩⟩,⟨⟨⟨Z255,(R (R Z5705 u60 60) u124 124),Z255,Z255⟩,⟨(R u20 Z1202 20),(R (R Z7454 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2314 109),Z3773⟩,⟨⟨Z466,Z6134,Z466,Z466⟩,Z1391,(R (R (R Z2680 u84 84) u100 100) u124 124),Z4847⟩,⟨⟨Z581,Z6446,Z581,Z581⟩,(R u93 Z1531 93),Z2964,Z5121⟩,⟨⟨(R Z988 u81 81),Z6842,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R (R Z1920 u97 97) u102 102) u103 103),Z3395,(R (R Z5446 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5509,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R Z7081 u16 16) u80 80),Z1042,Z1042⟩,Z2152,Z3512⟩,⟨⟨Z300,(R (R Z5857 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1281 93),(R (R Z7487 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48),Z3880⟩,⟨⟨Z503,Z6270,Z503,Z503⟩,(R u20 Z1430 20),(R Z2783 u102 102),Z4952⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6536,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1590 93),(R (R Z3050 u124 124) u127 127),(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1118,(R (R Z7409 u16 16) u80 80),Z1118,Z1118⟩,Z2199,Z3591⟩,⟨⟨(R Z349 u103 103),(R Z6000 u40 40),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1330,Z7740,Z1330,Z1330⟩,(R u113 Z2552 113),(R (R Z4760 u39 39) u103 103)⟩,⟨⟨Z541,(R (R Z6326 u16 16) u80 80),Z541,Z541⟩,(R u93 Z1486 93),Z2845,(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6596,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R (R Z1658 u80 80) u88 88),(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R Z5244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5647 u60 60) u124 124),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1164,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1164,Z1164⟩,(R u48 Z2249 48),Z3722⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6062,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1357,(R u113 Z2613 113),Z4814⟩,⟨⟨Z560,Z6398,Z560,Z560⟩,(R u29 Z1503 29),(R Z2888 u88 88),Z5091⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6783 u16 16) u80 80),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,(R (R Z1817 u97 97) u103 103),Z3319,(R (R Z5310 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u20 Z1206 20),(R (R (R Z7461 u16 16) u40 40) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2318 109),Z3823⟩,⟨⟨Z477,Z6148,Z477,Z477⟩,Z1406,(R u113 Z2714 113),(R (R Z4879 u39 39) u103 103)⟩,⟨⟨(R Z591 u16 16),(R Z6460 u88 88),(R Z591 u16 16),(R Z591 u16 16)⟩,(R u93 Z1535 93),Z2989,Z5127⟩,⟨⟨(R u20 Z994 20),Z6855,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u38 Z1943 38),Z3427,(R (R Z5456 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1000 20),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R (R (R Z2080 u102 102) u103 103) u112 112),Z3455⟩,⟨⟨Z276,(R (R Z5747 u60 60) u124 124),Z276,Z276⟩,⟨(R u20 Z1212 20),(R (R Z7468 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u109 Z2324 109),Z3852⟩,⟨⟨Z489,Z6170,Z489,Z489⟩,Z1411,Z2749,(R (R Z4898 u60 60) u124 124)⟩,⟨⟨Z605,(R Z6478 u88 88),Z605,Z605⟩,(R u29 Z1556 29),(R Z2996 u124 124),(R (R Z5140 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5524 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2176,Z3533⟩,⟨⟨(R Z323 u39 39),Z5960,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1304 u81 81),(R Z7506 u88 88),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u113 Z2507 113),Z4739⟩,⟨⟨Z512,(R (R Z6294 u16 16) u80 80),Z512,Z512⟩,(R Z1462 u124 124),(R u63 Z2789 63),Z4964⟩,⟨⟨(R Z692 u16 16),Z6556,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1628,(R Z3180 u61 61),Z5209⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5584 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z7417 u16 16) u80 80),Z1140,Z1140⟩,Z2223,Z3615⟩,⟨⟨Z356,Z6016,Z356,Z356⟩,⟨Z1342,Z7832,Z1342,Z1342⟩,(R u113 Z2557 113),Z4772⟩,⟨⟨Z546,(R (R Z6342 u16 16) u80 80),Z546,Z546⟩,(R u93 Z1491 93),(R Z2866 u40 40),Z5058⟩,⟨⟨(R Z774 u80 80),(R Z6614 u40 40),(R Z774 u80 80),(R Z774 u80 80)⟩,(R u38 Z1731 38),(R u63 Z3273 63),(R (R Z5255 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5681 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z7443 u16 16) u80 80),Z1193,Z1193⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3759⟩,⟨⟨(R u1 Z415 1),Z6090,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1376,(R u36 (R u20 Z2644 20) 36),Z4827⟩,⟨⟨Z565,(R Z6418 u40 40),Z565,Z565⟩,(R u29 Z1508 29),(R u113 Z2921 113),Z5100⟩,⟨⟨(R Z962 u17 17),(R (R Z6791 u16 16) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,(R u36 Z1827 36),Z3330,(R (R Z5428 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),Z6958,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R u109 Z2110 109),Z3462⟩,⟨⟨Z287,(R (R Z5824 u39 39) u103 103),Z287,Z287⟩,⟨Z1216,(R (R Z7473 u16 16) u80 80),Z1216,Z1216⟩,(R u109 Z2361 109),Z3868⟩,⟨⟨Z496,Z6238,Z496,Z496⟩,(R u20 Z1415 20),Z2762,Z4910⟩,⟨⟨(R Z612 u80 80),Z6496,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u63 (R u29 Z1566 29) 63),(R u63 Z3016 63),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5529 u60 60) u124 124),Z88,Z88⟩,⟨Z1101,(R (R Z7398 u16 16) u80 80),Z1101,Z1101⟩,Z2185,Z3561⟩,⟨⟨Z331,Z5978,Z331,Z331⟩,⟨Z1316,(R Z7571 u88 88),Z1316,Z1316⟩,(R u113 Z2515 113),Z4749⟩,⟨⟨Z519,(R (R Z6306 u16 16) u80 80),Z519,Z519⟩,(R u29 Z1468 29),(R Z2810 u39 39),Z4977⟩,⟨⟨(R Z718 u80 80),Z6574,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1632 u16 16),Z3198,(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z5602,Z141,Z141⟩,⟨(R Z1145 u88 88),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2239,Z3620⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z6026,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,Z1347,(R u49 Z2586 49),Z4801⟩,⟨⟨Z551,(R Z6354 u88 88),Z551,Z551⟩,(R u93 Z1495 93),Z2871,Z5066⟩,⟨⟨(R u20 Z898 20),Z6666,(R u20 Z898 20),(R u20 Z898 20)⟩,(R (R Z1762 u97 97) u100 100),(R u48 Z3280 48),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5695 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),(R (R Z7447 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2306 45),Z3763⟩,⟨⟨(R u65 Z452 65),Z6118,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1383,(R (R Z2677 u84 84) u100 100),(R (R Z4841 u39 39) u103 103)⟩,⟨⟨Z575,Z6428,Z575,Z575⟩,(R u93 Z1528 93),(R u113 Z2939 113),Z5109⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R Z6822 u88 88),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u36 Z1834 36),Z3382,(R (R Z5440 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z5496 u60 60) u124 124),Z61,Z61⟩,⟨(R u20 Z1009 20),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2136,Z3467⟩,⟨⟨(R Z297 u102 102),(R (R Z5840 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1225,(R (R Z7481 u16 16) u80 80),Z1225,Z1225⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3877⟩,⟨⟨Z500,Z6258,Z500,Z500⟩,(R u20 Z1424 20),Z2773,Z4923⟩,⟨⟨(R Z617 u80 80),Z6510,(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1580 93),(R (R Z3046 u124 124) u127 127),(R (R Z5170 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5536,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1114,(R (R (R Z7403 u16 16) u40 40) u80 80),Z1114,Z1114⟩,Z2189,Z3572⟩,⟨⟨Z343,Z5986,Z343,Z343⟩,⟨Z1327,(R Z7671 u88 88),Z1327,Z1327⟩,(R u113 Z2549 113),Z4755⟩,⟨⟨Z531,(R (R (R Z6318 u16 16) u40 40) u80 80),Z531,Z531⟩,(R (R u29 Z1483 29) u61 61),(R (R Z2839 u103 103) u127 127),Z5000⟩,⟨⟨Z722,Z6586,Z722,Z722⟩,(R Z1655 u80 80),Z3209,(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5635 u60 60) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1154,(R (R (R Z7428 u16 16) u80 80) u88 88),Z1154,Z1154⟩,(R u48 Z2243 48),Z3697⟩,⟨⟨Z392,Z6046,Z392,Z392⟩,Z1354,(R u113 Z2603 113),Z4809⟩,⟨⟨Z557,Z6382,Z557,Z557⟩,(R u93 Z1499 93),Z2878,Z5071⟩,⟨⟨Z926,(R (R Z6780 u16 16) u80 80),Z926,Z926⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R Z5725 u39 39) u103 103),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1203,(R (R Z7455 u16 16) u80 80),Z1203,Z1203⟩,(R u109 Z2315 109),Z3774⟩,⟨⟨Z471,Z6136,Z471,Z471⟩,Z1394,(R u49 Z2682 49),Z4852⟩,⟨⟨Z585,(R Z6450 u88 88),Z585,Z585⟩,(R u93 Z1532 93),Z2965,Z5123⟩,⟨⟨(R u20 Z990 20),Z6847,(R u20 Z990 20),(R u20 Z990 20)⟩,(R u38 Z1930 38),Z3399,Z5450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2156,Z3519⟩,⟨⟨Z302,Z5858,Z302,Z302⟩,⟨(R u93 Z1286 93),(R Z7489 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u48 (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) 48),Z3881⟩,⟨⟨Z504,Z6272,Z504,Z504⟩,Z1440,(R Z2784 u102 102),Z4955⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6538 u40 40),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1591 93),(R u109 (R u93 Z3141 93) 109),Z5181⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5569 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1119,(R (R Z7410 u16 16) u80 80),Z1119,Z1119⟩,Z2204,Z3595⟩,⟨⟨(R Z350 u103 103),Z6004,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1332,Z7748,Z1332,Z1332⟩,(R u113 Z2553 113),Z4764⟩,⟨⟨Z542,(R (R Z6328 u16 16) u80 80),Z542,Z542⟩,(R u93 Z1487 93),Z2847,(R (R Z5039 u60 60) u124 124)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6600,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1712,Z3264,Z5245⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5650 u60 60) u124 124),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1167,(R (R (R Z7433 u16 16) u80 80) u88 88),Z1167,Z1167⟩,(R u48 (R u36 Z2253 36) 48),Z3733⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6068,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1358,(R u113 Z2614 113),Z4815⟩,⟨⟨Z561,(R Z6402 u88 88),Z561,Z561⟩,(R u29 Z1504 29),(R Z2890 u88 88),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6784 u16 16) u80 80),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R u36 Z1820 36),Z3320,Z5418⟩⟩,⟨⟨⟨Z264,(R (R Z5730 u39 39) u103 103),Z264,Z264⟩,⟨(R u20 Z1207 20),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2319 109),Z3825⟩,⟨⟨Z478,Z6154,Z478,Z478⟩,Z1407,Z2731,(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124)⟩,⟨⟨Z594,(R (R Z6464 u40 40) u88 88),Z594,Z594⟩,(R u93 Z1536 93),Z2990,(R (R Z5130 u39 39) u103 103)⟩,⟨⟨(R u20 Z995 20),Z6863,(R u20 Z995 20),(R u20 Z995 20)⟩,(R (R (R u38 Z1946 38) u40 40) u46 46),Z3434,Z5457⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5481 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1001 20),(R (R Z6944 u16 16) u80 80),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3456⟩,⟨⟨Z281,(R (R Z5750 u60 60) u124 124),Z281,Z281⟩,⟨(R u20 Z1213 20),(R (R Z7469 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u109 Z2325 109),Z3854⟩,⟨⟨Z491,Z6200,Z491,Z491⟩,Z1412,(R u38 Z2750 38),Z4899⟩,⟨⟨Z606,(R Z6486 u88 88),Z606,Z606⟩,(R u63 (R u29 Z1557 29) 63),(R Z2998 u124 124),Z5141⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2177,Z3540⟩,⟨⟨(R Z325 u39 39),Z5968,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1307,(R Z7507 u88 88),Z1307,Z1307⟩,(R u113 Z2508 113),Z4740⟩,⟨⟨Z513,(R (R Z6298 u16 16) u80 80),Z513,Z513⟩,(R (R Z1463 u84 84) u124 124),(R u63 Z2796 63),Z4966⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z6564,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R Z1629 u16 16),(R (R Z3181 u46 46) u61 61),Z5211⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5590 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),(R (R Z7419 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2236,Z3617⟩,⟨⟨Z359,Z6020,Z359,Z359⟩,Z1343,(R u113 Z2558 113),(R (R Z4781 u60 60) u124 124)⟩,⟨⟨Z547,(R (R Z6346 u16 16) u80 80),Z547,Z547⟩,(R u93 Z1492 93),Z2867,Z5061⟩,⟨⟨Z776,Z6632,Z776,Z776⟩,(R (R (R Z1759 u97 97) u100 100) u102 102),(R u63 (R u48 Z3274 48) 63),Z5256⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R (R Z7444 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R Z2291 u112 112) u124 124),Z3760⟩,⟨⟨(R u65 Z434 65),Z6106,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1380,(R u36 (R u20 Z2647 20) 36),(R (R Z4830 u39 39) u103 103)⟩,⟨⟨Z568,(R Z6420 u40 40),Z568,Z568⟩,(R u29 Z1509 29),(R u113 Z2927 113),Z5103⟩,⟨⟨Z979,(R (R Z6792 u16 16) u80 80),Z979,Z979⟩,(R u36 Z1828 36),Z3331,(R (R Z5435 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5486 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1006 20),(R Z7011 u40 40),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R u109 Z2116 109),Z3463⟩,⟨⟨Z290,(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z290,Z290⟩,⟨(R u20 Z1218 20),(R (R Z7475 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u109 Z2362 109),Z3873⟩,⟨⟨Z497,Z6242,Z497,Z497⟩,Z1416,Z2764,(R (R Z4913 u39 39) u103 103)⟩,⟨⟨(R Z613 u80 80),Z6500,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1567 29),(R u63 Z3018 63),(R (R Z5165 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5530,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R (R Z7399 u16 16) u80 80) u88 88),Z1107,Z1107⟩,Z2186,Z3564⟩,⟨⟨Z332,Z5980,Z332,Z332⟩,⟨Z1317,(R Z7573 u88 88),Z1317,Z1317⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4751⟩,⟨⟨Z522,(R (R Z6310 u16 16) u80 80),Z522,Z522⟩,(R u29 Z1470 29),Z2817,(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R Z719 u80 80),Z6576,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1639,Z3206,Z5222⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5605 u60 60) u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1147 u88 88),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2240,Z3645⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z6028,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1348,(R u49 Z2589 49),Z4802⟩,⟨⟨Z554,Z6358,Z554,Z554⟩,(R u93 Z1496 93),Z2872,Z5067⟩,⟨⟨Z900,Z6705,Z900,Z900⟩,(R (R Z1763 u97 97) u102 102),(R u48 Z3284 48),(R (R Z5290 u39 39) u103 103)⟩⟩,⟨⟨⟨Z244,(R (R Z5702 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1199 u88 88),(R (R Z7451 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z3764⟩,⟨⟨Z455,(R Z6122 u88 88),Z455,Z455⟩,Z1388,(R (R (R Z2678 u84 84) u100 100) u124 124),Z4845⟩,⟨⟨Z579,Z6434,Z579,Z579⟩,(R u93 Z1529 93),Z2942,(R (R Z5112 u60 60) u124 124)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6839,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u36 Z1838 36),Z3385,Z5441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z5503 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1010 20),(R (R Z7078 u16 16) u80 80),(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z2146,Z3501⟩,⟨⟨(R Z298 u102 102),(R (R Z5847 u60 60) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1255 29),(R (R Z7482 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u48 (R (R (R Z2456 u40 40) u46 46) u47 47) 48),Z3878⟩,⟨⟨Z501,Z6260,Z501,Z501⟩,Z1425,Z2775,(R (R Z4929 u39 39) u103 103)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6512,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1581 93),(R (R Z3047 u124 124) u127 127),(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5559 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1116,(R (R Z7404 u16 16) u80 80),Z1116,Z1116⟩,Z2197,Z3575⟩,⟨⟨Z347,Z5990,Z347,Z347⟩,⟨Z1328,Z7734,Z1328,Z1328⟩,(R u113 Z2550 113),Z4756⟩,⟨⟨Z536,(R (R Z6321 u16 16) u80 80),Z536,Z536⟩,(R u93 Z1484 93),Z2840,(R (R Z5009 u60 60) u124 124)⟩,⟨⟨Z724,Z6588,Z724,Z724⟩,(R (R Z1656 u80 80) u88 88),(R u63 Z3216 63),Z5233⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5639,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1155,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1155,Z1155⟩,Z2246,Z3708⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6050,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1355,(R u113 Z2604 113),(R (R Z4810 u60 60) u124 124)⟩,⟨⟨Z558,Z6386,Z558,Z558⟩,(R u29 Z1501 29),Z2880,Z5088⟩,⟨⟨Z927,(R (R (R Z6781 u16 16) u80 80) u88 88),Z927,Z927⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z3314 u112 112) u127 127),(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨Z261,(R (R Z5726 u39 39) u103 103),Z261,Z261⟩,⟨Z1204,(R (R Z7459 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2316 109),Z3820⟩,⟨⟨Z472,Z6142,Z472,Z472⟩,Z1395,(R u49 Z2693 49),(R (R Z4856 u60 60) u124 124)⟩,⟨⟨(R Z588 u16 16),(R Z6456 u88 88),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u93 Z1533 93),Z2978,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨(R u20 Z992 20),Z6849,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u38 Z1931 38),Z3412,(R (R Z5451 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5518 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u17 17),(R (R Z7195 u16 16) u80 80),(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z2157 u46 46),Z3528⟩,⟨⟨Z305,(R (R Z5860 u60 60) u124 124),Z305,Z305⟩,⟨(R u93 Z1287 93),Z7494,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u48 (R (R (R Z2461 u16 16) u40 40) u46 46) 48),Z3882⟩,⟨⟨Z506,Z6278,Z506,Z506⟩,Z1442,(R Z2785 u102 102),(R (R Z4958 u39 39) u103 103)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6540 u40 40),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1593 93),(R u109 (R u93 Z3150 93) 109),(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5573,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1120,Z1120⟩,Z2205,Z3596⟩,⟨⟨(R Z351 u103 103),Z6006,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1333,Z7758,Z1333,Z1333⟩,(R u113 Z2554 113),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨Z543,(R (R Z6330 u16 16) u80 80),Z543,Z543⟩,(R u93 Z1488 93),Z2849,(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R Z771 u80 80),(R Z6604 u40 40),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u38 (R u36 Z1723 36) 38),(R u63 (R u48 Z3267 48) 63),Z5247⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z5655 u39 39) u103 103),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1169,(R (R (R Z7436 u16 16) u40 40) u80 80),Z1169,Z1169⟩,(R u48 Z2255 48),Z3735⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z6070 u40 40),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1359,(R u113 Z2615 113),(R (R Z4818 u39 39) u103 103)⟩,⟨⟨Z562,Z6410,Z562,Z562⟩,(R u29 Z1505 29),(R u49 Z2895 49),Z5096⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R Z6785 u16 16) u40 40) u80 80),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R u36 Z1821 36),Z3321,Z5419⟩⟩,⟨⟨⟨(R u38 Z265 38),(R (R Z5735 u60 60) u124 124),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1209,(R (R (R Z7464 u16 16) u40 40) u80 80),Z1209,Z1209⟩,(R u109 Z2320 109),Z3826⟩,⟨⟨Z483,Z6156,Z483,Z483⟩,Z1408,Z2734,(R (R Z4881 u39 39) u103 103)⟩,⟨⟨Z599,(R Z6468 u88 88),Z599,Z599⟩,Z1553,Z2991,Z5132⟩,⟨⟨(R u20 Z996 20),Z6873,(R u20 Z996 20),(R u20 Z996 20)⟩,(R (R (R u38 Z1950 38) u40 40) u46 46),Z3451,Z5458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19684 ok19684)
