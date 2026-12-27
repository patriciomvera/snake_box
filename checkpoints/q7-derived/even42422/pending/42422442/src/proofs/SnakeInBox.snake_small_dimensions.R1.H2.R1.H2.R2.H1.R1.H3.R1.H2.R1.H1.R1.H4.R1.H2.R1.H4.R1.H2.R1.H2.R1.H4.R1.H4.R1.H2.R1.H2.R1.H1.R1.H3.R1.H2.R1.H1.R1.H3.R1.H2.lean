import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s40514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224719085) (lf 8559928838321111941132) (lf 57349)) (node (lf 125905692565637) (lf 7822194185559232315408) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228243487) (lf 139650191573046) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 9298122900026426048596) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155085) (lf 3178761) (lf 9076734923155465437220) (lf 1155085)) (node (lf 61026184060943) (lf 7822131141761518780444) (lf 61026184060943) (lf 61026184060943)) (node (lf 4899528773) (lf 9371765739143089799212) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 738675560972320788) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473613) (lf 3350935) (lf 9076861041537218084932) (lf 3288473613)) (node (lf 16308936883) (lf 8855355975473992138780) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 9371900848231422787630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 882796796832153638) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 171527639580724) (lf 109961766567966) (lf 171527639580724) (lf 171527639580724)) (node (lf 6510272597) (lf 112163071557696) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 1098986071620747332) (lf 2007157) (lf 2007157)))) (node (node (node (lf 172037) (lf 9445881521099734106302) (lf 8560172032700990390284) (lf 172037)) (node (lf 126456052433063) (lf 7527082309176361648144) (lf 126456052433063) (lf 126456052433063)) (node (lf 4362543153) (lf 138551887888456) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 738675560435449868) (lf 942181) (lf 942181))) (node (node (lf 112711552835723) (lf 3391773) (lf 9445561724836340236336) (lf 112711552835723)) (node (lf 131403384971431) (lf 131951865233436) (lf 131403384971431) (lf 131403384971431)) (node (lf 663625) (lf 7896125292435443646508) (lf 663625) (lf 663625)) (node (lf 16175145189) (lf 1062934734143586324) (lf 16175145189) (lf 16175145189))) (node (node (lf 5570207763) (lf 3293511) (lf 9445840960107865620550) (lf 5570207763)) (node (lf 101716973740197) (lf 9298239962830412316700) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 7822338320538517733428) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 1130538757541249062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 3539327) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 9298113863140357341214) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 9298113881832055013440) (lf 1810635) (lf 1810635)) (node (lf 16443547829) (lf 1107994370387132486) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 122887) (lf 17249067261) (lf 9445525677347623534606) (lf 122887)) (node (lf 59926672416805) (lf 8265006115321614434320) (lf 59926672416805) (lf 59926672416805)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1062934733606715404) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980976582788) (lf 3162407) (lf 9445669811227397324848) (lf 7527046286980976582788)) (node (lf 62126769446959) (lf 95667980976156) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772246155) (lf 9298239971626505338924) (lf 15772246155) (lf 15772246155)) (node (lf 62129722466349) (lf 1130512368188047382) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645553156100) (lf 3539291) (lf 9445831974898843418734) (lf 10182981059645553156100)) (node (lf 9002839869819446395028) (lf 94568603549726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771796639890) (lf 7527136373262611120182) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 111225898279995991998988336) (lf 1130534360165761072) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 117659287601196) (lf 2056347) (lf 2056347)) (node (lf 8389402717) (lf 117661166649416) (lf 8389402717) (lf 8389402717)) (node (lf 16577650871) (lf 1062977065811017832) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 145136608657412) (lf 17248952513) (lf 9076861016248450646038) (lf 145136608657412)) (node (lf 97318390243469) (lf 131951059927056) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026937276696404100) (lf 7527055302971760164908) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 882790748645785614) (lf 1892455) (lf 1892455))) (node (node (lf 711647915559436422) (lf 3309873) (lf 9445804923614265196600) (lf 711647915559436422)) (node (lf 106114751766673) (lf 9371765730346996776988) (lf 106114751766673) (lf 106114751766673)) (node (lf 100344827939109294114897932) (lf 8855301942174068244526) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 936838892849070116) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47830836371463) (lf 3285391) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091751) (lf 8855247890182446678046) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653250196) (lf 131953610063926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303419347121) (lf 1130533261190987832) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6509813777) (lf 105562780467216) (lf 6509813777) (lf 6509813777)) (node (lf 16980123837) (lf 105565196386356) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 9371909871923351961676) (lf 16980353181) (lf 16980353181)) (node (lf 140753999134904) (lf 1108015258960576620) (lf 140753999134904) (lf 140753999134904))))) (node (node (node (node (lf 155655) (lf 9445872513900345000124) (lf 6493992581253686394892) (lf 155655)) (node (lf 125356406513796) (lf 6715398548333900709904) (lf 125356406513796) (lf 125356406513796)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 1056865) (lf 9372081013107238862932) (lf 1056865) (lf 1056865))) (node (node (lf 42333143965709) (lf 3293449) (lf 9445795905419894161444) (lf 42333143965709)) (node (lf 61026049777679) (lf 9297870667660967264284) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 7822284272944942678060) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 792718756500865044) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219409) (lf 3522881) (lf 9445831951809099235396) (lf 5436219409)) (node (lf 1089971177462849682) (lf 117658213859356) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62128917192781) (lf 9372026949020989390894) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788374758) (lf 936839992360697894) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 7822338308443889827870) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634376) (lf 8855355995265201438784) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 68727329169461) (lf 1153029267149291588) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 2105473) (lf 8707800028486463782924) (lf 4630618117)) (node (lf 3154485291) (lf 9297969740255699828752) (lf 3154485291) (lf 3154485291)) (node (lf 96718788228421268288241712) (lf 117661435084876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 792718755963994124) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3359007) (lf 8707746005082144538672) (lf 95118293082253)) (node (lf 131404458745999) (lf 6715389547731715719196) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147973) (lf 9371864818334892130348) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1107970730417373204) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 3490125) (lf 9076861048134287851600) (lf 12013707411)) (node (lf 134702322573461) (lf 95668115193886) (lf 134702322573461) (lf 134702322573461)) (node (lf 132505178546321) (lf 116560312827956) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856716849) (lf 1130504673351368752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1946329101) (lf 6346382602065745772560) (lf 1946329101) (lf 1946329101)) (node (lf 1548459) (lf 9371909846634584522782) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 9371909865326282195008) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1130531063778312272) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 17249067233) (lf 7674584206371291693076) (lf 1543626759)) (node (lf 90671650296583557193433100) (lf 7527172381168909221904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 11953940561512800755716) (lf 123159664394326) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852564517) (lf 1098963530625744908) (lf 7852564517) (lf 7852564517))) (node (node (lf 81604190059559036492267526) (lf 3309863) (lf 9445777897618454413360) (lf 81604190059559036492267526)) (node (lf 62125695672337) (lf 9297942725255005323292) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388921869) (lf 9371756733043346669614) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091627) (lf 1062934734277804054) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537312389) (lf 3195235) (lf 10537312389) (lf 10537312389)) (node (lf 31339772796967) (lf 9371720695450234617886) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433477) (lf 8855301946572114755638) (lf 7852433477) (lf 7852433477)) (node (lf 141303419363565) (lf 1130538758212337712) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 7084261372214724771856) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 139649520484396) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 9298113886230101524552) (lf 6241820701) (lf 6241820701)) (node (lf 17249001717) (lf 1099005862830047336) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 145140366835718) (lf 3162371) (lf 7674674287159932289060) (lf 145140366835718)) (node (lf 103915460010125) (lf 9298113855443775946768) (lf 103915460010125) (lf 103915460010125)) (node (lf 1468220762355195910) (lf 9371729710346070769708) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7047274535) (lf 936833944174329870) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3359031) (lf 8781541999571487998020) (lf 783713206178758790)) (node (lf 864788446912544912) (lf 7822284264148849655836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871693) (lf 112161863598126) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 1062939682415673380) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044238822162438) (lf 3457393) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 100066161770526) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 9371900852629469298742) (lf 7986667543) (lf 7986667543)) (node (lf 132506789224625) (lf 1153022670079524920) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6510092317) (lf 116557896908816) (lf 6510092317) (lf 6510092317)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 9372081008709192351820) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 1130537662861443182) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1138821) (lf 70927023792239) (lf 6494001588452941152268) (lf 1138821)) (node (lf 1324087980348203014) (lf 95667175669776) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819292319) (lf 138551351017536) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 107762542403652) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81000833945388945089052676) (lf 3162383) (lf 7674737338654227218470) (lf 81000833945388945089052676)) (node (lf 97318524510351) (lf 98966515908636) (lf 97318524510351) (lf 97318524510351)) (node (lf 7047028807) (lf 9298023798844391161900) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551800420) (lf 882790749048438804) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 114910844559501) (lf 3227973) (lf 9445669823322025230406) (lf 114910844559501)) (node (lf 29140480991253) (lf 139648446742556) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192721) (lf 7527136372163099492404) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788341934) (lf 1062940778772611099) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12349259924) (lf 3506557) (lf 12349259924) (lf 12349259924)) (node (lf 12953526453) (lf 9371864810638310735902) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 117660629778496) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 1044943975603830854) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 10000375941) (lf 70927023743073) (lf 9003074034455920082956) (lf 10000375941)) (node (lf 15772000427) (lf 7822239221555506102288) (lf 15772000427) (lf 15772000427)) (node (lf 869299194305118384) (lf 139651667968076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 882790748511567884) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3490079) (lf 8707755012281399296048) (lf 112710479093893)) (node (lf 8781505959783715651726) (lf 94568469331996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114362699792580) (lf 138550008840236) (lf 114362699792580) (lf 114362699792580)) (node (lf 15906726059) (lf 738675561106538518) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 9445795942803289505896) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 1294366) (lf 134702591025301) (lf 134702591025301)) (node (lf 1080987069898621072) (lf 139650057355316) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 70926084186161) (lf 1130512369932877872) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85837127663780156267462668) (lf 7526974222785304559632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 9372080983420424912926) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 9298239982621621616704) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 1130534362313244752) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 141304358772929) (lf 7231916392896497319958) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 112159850332176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125908377215173) (lf 131956428636256) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1153006726154289164) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3440941) (lf 9445804919216218685488) (lf 87420906365067)) (node (lf 11216124835161333678096) (lf 98966515908636) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51132727140421) (lf 8855256906177794457646) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091621) (lf 747687708499165220) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14295408773) (lf 3228009) (lf 14295408773) (lf 14295408773)) (node (lf 65424767508503) (lf 7822203200455068467230) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 7896107283534492270646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192074417) (lf 1130511270958104632) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 999886538786652302) (lf 8264852992934283558928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 112161863598126) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 138552156323916) (lf 15101305037) (lf 15101305037)) (node (lf 17249001657) (lf 1153049058358591592) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2885804043) (lf 3227907) (lf 8781532974780047196196) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 9372026932528314974224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118210990497927) (lf 7822230229749414133804) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 1062934733740933134) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175854093) (lf 3277113) (lf 8560226106682844512324) (lf 26939175854093)) (node (lf 1080969475564880016) (lf 9298023790048298139676) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 130306155323533) (lf 116559910174766) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574767) (lf 1098968479434702884) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282159251) (lf 3277173) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 7527136360068471586846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 9298167919530025418806) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395))) (node (node (lf 1297089473536049168) (lf 139647641436176) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 139652204838996) (lf 8523603999) (lf 8523603999)) (node (lf 2056435) (lf 1153052356893474926) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 8560081960708442816524) (lf 1204363)) (node (lf 10847144912193109417990) (lf 9297942718657935556624) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325151) (lf 116561655005256) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668560) (lf 698139315498287116) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95117487743115) (lf 3277077) (lf 8707908129171172032550) (lf 95117487743115)) (node (lf 105015240155279) (lf 112160655638556) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047028805) (lf 7822320301741961707564) (lf 7047028805) (lf 7047028805)) (node (lf 1621357445551784008) (lf 936833944576983060) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 114361021636750) (lf 3162439) (lf 8781713137456840015942) (lf 114361021636750)) (node (lf 64324987297813) (lf 8855401011470265925660) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 9371810779537410097204) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084202605) (lf 1130534359494672422) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269787) (lf 3408255) (lf 1269787) (lf 1269787)) (node (lf 499763) (lf 131951999451166) (lf 499763) (lf 499763)) (node (lf 614427) (lf 139650862661696) (lf 614427) (lf 614427)) (node (lf 16980549861) (lf 1071965573368102982) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 70926889525313) (lf 7674584203072756809742) (lf 13221666949)) (node (lf 1053937981860438154) (lf 7379562399781945344016) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1153027620231119024) (lf 1966192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 936833944040112140) (lf 7315726437) (lf 7315726437))) (node (node (lf 7526974222789667537028) (lf 3227941) (lf 8560226095687728234544) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 9371720694350722990108) (lf 35737416622125) (lf 35737416622125)) (node (lf 127557309112516) (lf 8855401020266358947884) (lf 127557309112516) (lf 127557309112516)) (node (lf 1941613) (lf 1130504671606538262) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3342681) (lf 9445804952201567518828) (lf 46732801187861)) (node (lf 134702322458773) (lf 131951999451166) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 9371909858729212428340) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 1130531061630828592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990878240020267148) (lf 8855139796094808195088) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1466523) (lf 109962706092076) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 8265060189303468556360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783959) (lf 1130538760359821392) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11208417415) (lf 141304224686305) (lf 8707745990788493377558) (lf 11208417415)) (node (lf 95119232770189) (lf 9371864802941729341456) (lf 95119232770189) (lf 95119232770189)) (node (lf 125908377182341) (lf 139654083887216) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 1130494775464869902) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938927759) (lf 3457327) (lf 9002893914660080746552) (lf 96217938927759)) (node (lf 132503030849709) (lf 100066027552796) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162573) (lf 105564793733166) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 882795697320525860) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 3178861) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 9371729702649489375262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364932) (lf 9371864823832450269238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 1130517868027969592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2080612369) (lf 94567664025616) (lf 2080612369) (lf 2080612369)) (node (lf 8389107741) (lf 123156980039726) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 9298113888429124780108) (lf 16980353237) (lf 16980353237)) (node (lf 16443580601) (lf 1099008061853302892) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13624254603) (lf 3350935) (lf 8560226089090658467876) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 6641539521041959993372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 126457260597382) (lf 100067101294636) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577798375) (lf 1130537656418992142) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957263) (lf 3440955) (lf 8781695121958818873412) (lf 5435957263)) (node (lf 3557187603) (lf 7822320292945868685340) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 138550143057966) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584177088541540398) (lf 1153059504323035172) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 109964048269376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880275) (lf 1062957274601717828) (lf 16577880275) (lf 16577880275))) (node (node (lf 1315106069726666756) (lf 7084324422609508073488) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8523358271) (lf 1490998) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 138553498501216) (lf 17114587351) (lf 17114587351)) (node (lf 114852675792889672658419772) (lf 1153059509691744372) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))))) (node (node (node (node (node (lf 90117) (lf 139104664527037) (lf 8707502790911056789516) (lf 90117)) (node (lf 98967590576260) (lf 8855211853688846254096) (lf 98967590576260) (lf 98967590576260)) (node (lf 8523341871) (lf 109964048269376) (lf 8523341871) (lf 8523341871)) (node (lf 794717) (lf 9371909876321398472788) (lf 794717) (lf 794717))) (node (node (lf 24740957888523) (lf 3211529) (lf 9445669804630327558180) (lf 24740957888523)) (node (lf 25841409253391) (lf 7895918118056491204636) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 7379562415175108132908) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1130493676355878932) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957261) (lf 3375425) (lf 9445795923012080205892) (lf 5435957261)) (node (lf 12282388627) (lf 9298077833243826683932) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 8855401021365870575662) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 1130511269750145062) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 171528109367350) (lf 8855337962174994251806) (lf 171528109367350) (lf 171528109367350)) (node (lf 5839167561) (lf 7822338327135587500096) (lf 5839167561) (lf 5839167561)) (node (lf 68727329415253) (lf 1130537660042870852) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 303109) (lf 9445881521099733975230) (lf 8560181039900245147660) (lf 303109)) (node (lf 126455515504774) (lf 98965710602256) (lf 126455515504774) (lf 126455515504774)) (node (lf 70922862534705) (lf 139651399532616) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 1130493675819008012) (lf 876647) (lf 876647))) (node (node (lf 86321394720901) (lf 3473693) (lf 7305793455477668479024) (lf 86321394720901)) (node (lf 131403384971407) (lf 138548935098396) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047094345) (lf 8265060173910305767468) (lf 7047094345) (lf 7047094345)) (node (lf 15638241481) (lf 1130533258775068692) (lf 15638241481) (lf 15638241481))) (node (node (lf 3422740499) (lf 3342663) (lf 8707908152260916215888) (lf 3422740499)) (node (lf 101716973740181) (lf 9372026939125384740892) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 8855355988668131672116) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856913457) (lf 1153012774474874918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 3342721) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 9371900839435329765406) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 9371900858127027437632) (lf 2056413) (lf 2056413)) (node (lf 16443416757) (lf 1130538759688732742) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 188423) (lf 141304359002353) (lf 8781532962685419290638) (lf 188423)) (node (lf 59926672416781) (lf 8855301925681393827856) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734412128261) (lf 131955623329876) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1130533258238197772) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3211559) (lf 8707908134668730171440) (lf 1171471)) (node (lf 62125695688721) (lf 7822203199355556839452) (lf 62125695688721) (lf 62125695688721)) (node (lf 128656552321162) (lf 9372026947921477763116) (lf 128656552321162) (lf 128656552321162)) (node (lf 68726792233005) (lf 936833944711200790) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312403) (lf 3318163) (lf 10537312403) (lf 10537312403)) (node (lf 9002857884217955877012) (lf 7822194193255813709854) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 105565330604086) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 1098975076504469552) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 2080563215) (lf 6420178585559972954128) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 123156845821996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 131954818023496) (lf 6510321693) (lf 6510321693)) (node (lf 140204310421719) (lf 1130533264412213352) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1188989885118201860) (lf 17248821441) (lf 7674593222366639472676) (lf 1188989885118201860)) (node (lf 130304007577765) (lf 138548129792016) (lf 130304007577765) (lf 130304007577765)) (node (lf 1026937276964839556) (lf 95669054717996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449944167) (lf 1130511268139532302) (lf 7449944167) (lf 7449944167))) (node (node (lf 783705509597364358) (lf 3391797) (lf 7674737355146901635140) (lf 783705509597364358)) (node (lf 132504104607917) (lf 7379562406379015110684) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724082885) (lf 9298023799943902789678) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167084) (lf 1130517866685792292) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 9297969747952281223198) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 1071957876786708536) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6510092319) (lf 109960827043856) (lf 6510092319) (lf 6510092319)) (node (lf 12685058221) (lf 109963242962996) (lf 12685058221) (lf 12685058221)) (node (lf 9298167940976408625308) (lf 8855446073854818779212) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 135256306679992) (lf 1130538762238869612) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 155659) (lf 9445872513899808129212) (lf 7674584201973245181964) (lf 155659)) (node (lf 1026919682631049348) (lf 7084333429808762830864) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575583) (lf 117660629778496) (lf 12953575583) (lf 12953575583)) (node (lf 8657838161) (lf 9298239994716249522262) (lf 8657838161) (lf 8657838161))) (node (node (lf 42334217707533) (lf 3326217) (lf 8707745999584586399782) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 9371657643955939688476) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416071) (lf 7896071249239915102252) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266164902) (lf 1130500273425743892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97316511015053) (lf 3547567) (lf 8560226107782356140102) (lf 97316511015053)) (node (lf 1482805) (lf 123155772080156) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 9372080992216517935150) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017710) (lf 1130517866820010022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416376981) (lf 3416479) (lf 12416376981) (lf 12416376981)) (node (lf 12953526455) (lf 7896125284738862252062) (lf 12953526455) (lf 12953526455)) (node (lf 189121772027976) (lf 9298077853035035983936) (lf 189121772027976) (lf 189121772027976)) (node (lf 13724936101522781798484) (lf 1153059506470518852) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 2483200005) (lf 70927023841393) (lf 9445669791436188024844) (lf 2483200005)) (node (lf 7181033515) (lf 7084369458605781860368) (lf 7181033515) (lf 7181033515)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 1130500272888872972) (lf 1925349) (lf 1925349))) (node (node (lf 112710479126669) (lf 3408159) (lf 8781532981377116962864) (lf 112710479126669)) (node (lf 7010555477762724118670) (lf 7084324429206577840156) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035271) (lf 116559775957036) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 1130538756333289492) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3244369) (lf 9445795929609149972560) (lf 14161191059)) (node (lf 103916265447589) (lf 100066161770526) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353681) (lf 117659824472116) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186217) (lf 882802294390292528) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4093878285) (lf 6641530507245635469328) (lf 4093878285) (lf 4093878285)) (node (lf 1548443) (lf 9298167906335885885470) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 8855446067257749012544) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 1062963871671484496) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764852231) (lf 17249067201) (lf 8707655917696434176020) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 109960827043856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940565910847266820) (lf 131955757547606) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6778560549) (lf 1130537656284774412) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961376916589078724614) (lf 3326247) (lf 8781713125362212110384) (lf 9961376916589078724614)) (node (lf 62126769446929) (lf 9371729701549977747484) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928551710789) (lf 7084369475098456277038) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873069) (lf 1071941933532561430) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12147990677) (lf 3309923) (lf 12147990677) (lf 12147990677)) (node (lf 34638441930791) (lf 6715398556030482104350) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704818709) (lf 9298023804341949300790) (lf 5704818709) (lf 5704818709)) (node (lf 132507192107217) (lf 1153018270220419099) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 105014031999119) (lf 7526983229984559317008) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575901) (lf 98967723868206) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 116561923440716) (lf 8389369933) (lf 8389369933)) (node (lf 16577896681) (lf 1130537662458789992) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 145140366835716) (lf 3187075) (lf 7305793448880598712356) (lf 145140366835716)) (node (lf 130304812884133) (lf 9371900831738748370960) (lf 130304812884133) (lf 130304812884133)) (node (lf 1468229558448218118) (lf 7084360466799689891884) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986864231) (lf 1130517865209397262) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187857) (lf 3424567) (lf 9002902928456405270596) (lf 1187857)) (node (lf 1080969475564880044) (lf 7896071240443822080028) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323589) (lf 7896125293534955274286) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007367613317292) (lf 1130533259848810532) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10256777044239291965446) (lf 3482023) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968418967) (lf 7822239229252087496734) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 8855401025763917086774) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419117745) (lf 1153059505665212472) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6510092305) (lf 123154966773776) (lf 6510092305) (lf 6510092305)) (node (lf 16980091053) (lf 117659824472116) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 117661971955796) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 1108016360619688046) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747966) (lf 7231916387398939181068) (lf 1204357)) (node (lf 1324114369164197927) (lf 7822203192758487072784) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 17114325175) (lf 139650862661696) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 129752774959212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 81000834017446539126980612) (lf 3244303) (lf 8560181054193896308774) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 100066027552796) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436416069) (lf 9371810775139363586092) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960349040712) (lf 1130511268542185492) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96766755192972) (lf 3260741) (lf 8707908146763358076998) (lf 96766755192972)) (node (lf 31339638464533) (lf 8855392004271011168284) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226405969936) (lf 105565196386356) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1144045712696983726) (lf 1062940781927301158) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12349259924) (lf 3539325) (lf 12349259924) (lf 12349259924)) (node (lf 1515701) (lf 116558836432926) (lf 1515701) (lf 1515701)) (node (lf 778315) (lf 123158187999296) (lf 778315) (lf 778315)) (node (lf 16443662549) (lf 1130531063107223622) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 11074117765) (lf 70927023743041) (lf 9076861010750892507148) (lf 11074117765)) (node (lf 11745452171) (lf 8855256889685120040976) (lf 11745452171) (lf 11745452171)) (node (lf 9445602264933595545776) (lf 1736788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990891) (lf 1130511268005314572) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835717) (lf 3244321) (lf 8781541988576371720240) (lf 112711552835717)) (node (lf 8781505959783715618958) (lf 7822194192156302082076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1044949476249747652) (lf 139649520484396) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 747682760361295894) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3178841) (lf 9445804950002544263272) (lf 1220629)) (node (lf 103915996881045) (lf 116558836432926) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609772716176) (lf 9371900851529957670964) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129722499121) (lf 936845489918836784) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914386137229) (lf 85771570872336) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 95669054717996) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 9372026958916594040896) (lf 1728667) (lf 1728667)) (node (lf 16577880279) (lf 1098992668690514000) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 17249050865) (lf 7305703369191469744150) (lf 10134610055)) (node (lf 90673421238059478307602444) (lf 7822338300747308433424) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117111478853765) (lf 138553498501216) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 698139315632504846) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387275) (lf 3457325) (lf 7305793459875714990136) (lf 96216999387275)) (node (lf 11216124835161333661712) (lf 9371756723147742019612) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 59928820162629) (lf 9297978763947629002798) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057823917) (lf 792723704772952100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295670933) (lf 3260777) (lf 14295670933) (lf 14295670933)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 112162400469046) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363537) (lf 891813891691561016) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 999903581552459926) (lf 8855148803294062952464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 1425454) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 139651667968076) (lf 16980386013) (lf 16980386013)) (node (lf 16577798329) (lf 1153059508886437992) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 5033287691) (lf 3285391) (lf 9445615761434799013924) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 9372080975723843518480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127007083520135) (lf 8855247897879028072492) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 1130533258372415502) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898509) (lf 3309881) (lf 8707800059272789360708) (lf 44531361898509)) (node (lf 1080969475564863632) (lf 9371810766343270563868) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 130306960629957) (lf 117659421818926) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 1130537657895387172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642899) (lf 3309941) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 105563719991326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 9298239977124063477814) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896691) (lf 1130517868833275972) (lf 16577896691) (lf 16577896691))) (node (node (lf 1297089473536032784) (lf 6420241635954756255760) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 4362592311) (lf 105565330604086) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 131955757547606) (lf 15101321431) (lf 15101321431)) (node (lf 2056427) (lf 1153059509289091182) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 80273610948740) (lf 141304358953199) (lf 8707655913298387664908) (lf 80273610948740)) (node (lf 100617059360903) (lf 9371729694952907980816) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 117661166649416) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589652176) (lf 1130484879725854732) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 112709673787531) (lf 3162391) (lf 9076861025044543668262) (lf 112709673787531)) (node (lf 131404458762415) (lf 1277980) (lf 131404458762415) (lf 131404458762415)) (node (lf 598085) (lf 7896107278036934131756) (lf 598085) (lf 598085)) (node (lf 16175145191) (lf 1130517865612050452) (lf 16175145191) (lf 16175145191))) (node (node (lf 114361021636748) (lf 3211591) (lf 9076861042636729712710) (lf 114361021636748)) (node (lf 93091568025198314593337364) (lf 9298122869240100470812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 7527172400960118521908) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 1098969578946330662) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 237595) (lf 3441023) (lf 237595) (lf 237595)) (node (lf 499755) (lf 138549069316126) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 7896161332227578953792) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549845) (lf 1130534361642156102) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221798021) (lf 70926889394241) (lf 7674638246268285353998) (lf 13221798021)) (node (lf 1417261) (lf 7527136352371890192400) (lf 1417261) (lf 1417261)) (node (lf 1153027620096901296) (lf 2064508) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1130517865075179532) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046280383705464964) (lf 3260709) (lf 8707800048277673082928) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 6715398554930970476572) (lf 26941189365777) (lf 26941189365777)) (node (lf 7181279307) (lf 9298122878036193493036) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 882790749182656534) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182836931262867980292) (lf 3359067) (lf 9076897092324469669996) (lf 10182836931262867980292)) (node (lf 6936804533563976614036) (lf 138549069316126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9298239976024551850036) (lf 14295916691) (lf 14295916691)) (node (lf 70926083956785) (lf 1062946279485440048) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 990895282651873428) (lf 9297861653864642740240) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056371) (lf 112161729380396) (lf 2056371) (lf 2056371)) (node (lf 1810525) (lf 9298077857433082495048) (lf 1810525) (lf 1810525)) (node (lf 17114783927) (lf 1153035862406725659) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355901063) (lf 141304224686273) (lf 9445615753738217619478) (lf 13355901063)) (node (lf 130303739125925) (lf 116557896908816) (lf 130303739125925) (lf 130303739125925)) (node (lf 1026937276964864197) (lf 139654889193596) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547845) (lf 792718756098211854) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911371) (lf 3178801) (lf 9445615772429915291704) (lf 96217938911371)) (node (lf 106114751783057) (lf 7822239228152575868956) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928551661581) (lf 7822284274044454305838) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1130511269615927332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327059) (lf 3195245) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407757334) (lf 7084360459103108497438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 116560447045686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 1044936279022436408) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 4362330141) (lf 95667175669776) (lf 4362330141) (lf 4362330141)) (node (lf 12953559221) (lf 131953073193006) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 9371900864724097204300) (lf 14832803997) (lf 14832803997)) (node (lf 17248886969) (lf 1130537662727225452) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11476787339) (lf 3482023) (lf 8707800041680603316260) (lf 11476787339)) (node (lf 1433647) (lf 7084261378811794538524) (lf 1433647) (lf 1433647)) (node (lf 1035945575462789254) (lf 7896026213243641315372) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257863) (lf 1107970730014720014) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288473615) (lf 3473723) (lf 9445777908613570691140) (lf 3288473615)) (node (lf 7717953587) (lf 9371846795140289593372) (lf 7717953587) (lf 7717953587)) (node (lf 8707800064226900869260) (lf 139649654702126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 792724804284579878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282159239) (lf 3277175) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9298023791147809767454) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 7822320312737077985344) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 1130533261996294212) (lf 16577880243) (lf 16577880243))) (node (node (lf 1315106070263537668) (lf 7379472327789397770256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4228309039) (lf 123157516910646) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 138554572243056) (lf 14967038111) (lf 14967038111)) (node (lf 114852675792889672658288700) (lf 1153056754939986038) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 8781289767206029213708) (lf 155653)) (node (lf 125356406571173) (lf 9297933711458680799248) (lf 125356406571173) (lf 125356406571173)) (node (lf 8523341855) (lf 112163071557696) (lf 8523341855) (lf 8523341855)) (node (lf 8657838161) (lf 9298239993616737894484) (lf 8657838161) (lf 8657838161))) (node (node (lf 42333143932939) (lf 3227913) (lf 8707908128071660404772) (lf 42333143932939)) (node (lf 61026049810471) (lf 8264852999531353325596) (lf 61026049810471) (lf 61026049810471)) (node (lf 4899528773) (lf 7527136367765052981292) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 747682760227078164) (lf 16577781959) (lf 16577781959))) (node (node (lf 401425) (lf 3408193) (lf 9003083072441500418116) (lf 401425)) (node (lf 16308953267) (lf 9371864809538799108124) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 9298122879135705120814) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 891803996086911014) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615985488007) (lf 3219847) (lf 100615985488007) (lf 100615985488007)) (node (lf 171528109367348) (lf 9298059819944828796958) (lf 171528109367348) (lf 171528109367348)) (node (lf 6510272585) (lf 7896125303430559924288) (lf 6510272585) (lf 6510272585)) (node (lf 68727329415221) (lf 1107993270875504708) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 565253) (lf 9445881521099197104318) (lf 8707754992490189996044) (lf 565253)) (node (lf 126456052375686) (lf 7822230214356251344912) (lf 126456052375686) (lf 126456052375686)) (node (lf 8657575993) (lf 1671244) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 747682759690207244) (lf 942183) (lf 942183))) (node (node (lf 95117487743109) (lf 3490077) (lf 7674728336952530599984) (lf 95117487743109)) (node (lf 131404458746023) (lf 139648446742556) (lf 131404458746023) (lf 131404458746023)) (node (lf 860233) (lf 8855355984270085161004) (lf 860233) (lf 860233)) (node (lf 16175145161) (lf 1071941933398343700) (lf 16175145161) (lf 16175145161))) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 8781695128555888640080) (lf 82814444134824463330082835)) (node (lf 99517816152213) (lf 9372080982320913285148) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 9298077846437966217268) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202577) (lf 1153059504457252902) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1269899) (lf 5829873768000938803216) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 8855401031261475225664) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 1153059506604736582) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 319495) (lf 141304359002337) (lf 9076861011850404134926) (lf 319495)) (node (lf 33538124849165) (lf 9298023783451228373008) (lf 33538124849165) (lf 33538124849165)) (node (lf 11953940565911115726917) (lf 138552693194836) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7315693605) (lf 1071941932861472780) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 3227943) (lf 8781695110963702595632) (lf 25840603766799)) (node (lf 35737416605713) (lf 7895990175650529263644) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630956) (lf 1044920335768289302) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12147925139) (lf 3514795) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424645268) (lf 8855211861385427648542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933445) (lf 7822284278442500816950) (lf 5704933445) (lf 5704933445)) (node (lf 111225898279994892218925104) (lf 1130537658700693552) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 4228112399) (lf 6641539514444890226704) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 131952938975276) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 139651399532616) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 1071984265065775208) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1188989885118201860) (lf 141303419248833) (lf 7674638258362913259556) (lf 1188989885118201860)) (node (lf 103915728511117) (lf 139647641436176) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 891797947900542990) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206245908618) (lf 3424565) (lf 8560181070686570725444) (lf 783713206245908618)) (node (lf 132503030833297) (lf 7527136358968959959068) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724082829) (lf 9371810776238875213870) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 1044925283906158628) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256632915856606773254) (lf 3375473) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 9371756724247253647390) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667591) (lf 139650191573046) (lf 7986667591) (lf 7986667591)) (node (lf 141303419314385) (lf 1130534360702631992) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 4362313745) (lf 112159850332176) (lf 4362313745) (lf 4362313745)) (node (lf 12685058205) (lf 112162266251316) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 9298239989218691383372) (lf 1826911) (lf 1826911)) (node (lf 140753999036600) (lf 1153059509154873452) (lf 140753999036600) (lf 140753999036600))))) (node (node (node (node (lf 1161938600137375748) (lf 9335178535360133824700) (lf 8560027917512914272268) (lf 1161938600137375748)) (node (lf 1368103) (lf 7379481334988652527632) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 123158187999296) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 9372026971011221946454) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 42334217805837) (lf 3195149) (lf 8781532975879558823974) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 94568469331996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7047028807) (lf 8265006130714777223212) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 828747553519894548) (lf 1908841) (lf 1908841))) (node (node (lf 114908697059469) (lf 3178821) (lf 8707800060372300988486) (lf 114908697059469)) (node (lf 31339638579237) (lf 131951865233436) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418129) (lf 100067638165556) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080995317913796782) (lf 1044926383417786406) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12349259924) (lf 3441021) (lf 12349259924) (lf 12349259924)) (node (lf 1515703) (lf 8855355976573503766558) (lf 1515703) (lf 1515703)) (node (lf 189122443133000) (lf 9371864829330008408128) (lf 189122443133000) (lf 189122443133000)) (node (lf 13724936101522781798452) (lf 936857584546742342) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 4630683653) (lf 70927023841377) (lf 8707908114877520871436) (lf 4630683653)) (node (lf 11745468587) (lf 7527091316375616405520) (lf 11745468587) (lf 11745468587)) (node (lf 141300197744825) (lf 131955086458956) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885))) (node (node (lf 112711552868493) (lf 3440927) (lf 9445615768031868780592) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 7379472334386467536924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 117659287601196) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1153006726691160084) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3342673) (lf 8781713156148537688168) (lf 12013723795)) (node (lf 101716973625493) (lf 105563719991326) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080978823225868432) (lf 131953475846196) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129722695761) (lf 1130511270421233712) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6241361933) (lf 7084252365015470014480) (lf 6241361933) (lf 6241361933)) (node (lf 2056381) (lf 9298239963929923944478) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 9298167925027583557696) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390102) (lf 1130533262801600592) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 2617434119) (lf 141304358904033) (lf 9076861015148939018260) (lf 2617434119)) (node (lf 90673421184014633310388236) (lf 9298059812248247402512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117111747322053) (lf 138552827412566) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1107970729880502284) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448974183116652550) (lf 3375405) (lf 9076861030542101807152) (lf 9961448974183116652550)) (node (lf 11215908654132681342992) (lf 7084360458003596869660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 100067235512366) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 1098963531296833558) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14295474325) (lf 3178857) (lf 14295474325) (lf 14295474325)) (node (lf 31339772698647) (lf 7527055295275178770462) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433429) (lf 9371810780636921724982) (lf 7852433429) (lf 7852433429)) (node (lf 141303419363561) (lf 1153018272033013808) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 122606218043535) (lf 86871082516496) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140541) (lf 105564793733166) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 117661435084876) (lf 8389369885) (lf 8389369885)) (node (lf 16577896633) (lf 1108013062084804712) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1138699) (lf 3195139) (lf 7674728330355460833316) (lf 1138699)) (node (lf 130303739076749) (lf 9298167898639304491024) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736550504451858438) (lf 7527082324569524437036) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927751) (lf 1044920335231418382) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140973581) (lf 3178809) (lf 9076689904751377694788) (lf 1140973581)) (node (lf 1080961229026328720) (lf 8265006121918684200988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 114912724033677) (lf 8855355985369596788782) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1071946881670430756) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279781031942) (lf 3178869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 9297978755151535980574) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 9298122883533751631926) (lf 135804116164807) (lf 135804116164807)) (node (lf 8892402629997261095088) (lf 891820488761327684) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1297071879068286992) (lf 131951059927056) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 16980091037) (lf 123157382692916) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 131955623329876) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 1130538762373087342) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138823) (lf 115457138711704186634616894) (lf 7305703363693911605260) (lf 1138823)) (node (lf 1324114368627269638) (lf 8264925050528321617936) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12819226783) (lf 112163608428616) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 130852286586990) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81000834017453136398098436) (lf 3424531) (lf 9076689888258703278118) (lf 81000834017453136398098436)) (node (lf 97318524477583) (lf 105563585773596) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 891797948303196180) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114358941237388) (lf 3293509) (lf 8781695123058330501190) (lf 114358941237388)) (node (lf 64325255864357) (lf 9298113862040845713436) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078722576) (lf 8855301945472603127860) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1974385) (lf 1130533259983028262) (lf 1974385) (lf 1974385))) (node (node (lf 1507478) (lf 3359103) (lf 1507478) (lf 1507478)) (node (lf 1581241) (lf 117658348077086) (lf 1581241) (lf 1581241)) (node (lf 778267) (lf 131954281152576) (lf 778267) (lf 778267)) (node (lf 16443662517) (lf 1062958374113345606) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 13221601413) (lf 70927023611969) (lf 9445795892225754628108) (lf 13221601413)) (node (lf 15772016811) (lf 9297978747454954586128) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231151800) (lf 1753174) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 133056612319460) (lf 891797947766325260) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112711552966797) (lf 3178789) (lf 9076689893756261417008) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 8855211860285916020764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 127556839325892) (lf 7896161321232462676012) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943787) (lf 792718756635082774) (lf 16040943787) (lf 16040943787))) (node (node (lf 46731190509587) (lf 3211609) (lf 9003083094431732973676) (lf 46731190509587)) (node (lf 134702859460773) (lf 117658348077086) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 8855401024664405458996) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 1130517867491098672) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121506572181645) (lf 7822122127965194256400) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 98967589650476) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 9372081002112122585152) (lf 2056395) (lf 2056395)) (node (lf 16577880247) (lf 1130537660848177232) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 17249050849) (lf 8707655918795945803798) (lf 11208351879)) (node (lf 97318390292645) (lf 8855355968876922372112) (lf 97318390292645) (lf 97318390292645)) (node (lf 125908377247941) (lf 139653010145376) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 738675560569667598) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 3506477) (lf 8707746009480191049784) (lf 87420906365063)) (node (lf 106114751783085) (lf 7084369465202851627036) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 9371765740242601426990) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091597) (lf 1130500274499485732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136348821) (lf 3309929) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855654) (lf 8855220868584682405918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 7896125297933001785398) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363505) (lf 1130512370469748792) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 999903581552459918) (lf 9297870661063897497616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 116559910174766) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 7896161338824648720460) (lf 15101304989) (lf 15101304989)) (node (lf 17248985321) (lf 1071986464089030764) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 9597722763) (lf 3293443) (lf 7674737337554715590692) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 86871887822876) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 126458200129735) (lf 9297969755648862617644) (lf 126458200129735) (lf 126458200129735)) (node (lf 6912794663) (lf 1071941932995690510) (lf 6912794663) (lf 6912794663))) (node (node (lf 139279) (lf 3359035) (lf 9445669822222513602628) (lf 139279)) (node (lf 1466419) (lf 7527172387765978988572) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 123156980039726) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 1130538757407031332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10671546503) (lf 3162487) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 7822284265248361283614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 9372026953419035902006) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662547) (lf 1044942876092203076) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 6641602564839673528336) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 109963377180726) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 138552827412566) (lf 17114603743) (lf 17114603743)) (node (lf 2072701) (lf 1108019659154571380) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1089541) (lf 141304358887615) (lf 9445525676248111906828) (lf 1089541)) (node (lf 127005875364007) (lf 6715425569931664982032) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 698140415009931276) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3277079) (lf 7674674293757002055728) (lf 95118293049483)) (node (lf 131403519221903) (lf 116558702215196) (lf 131403519221903) (lf 131403519221903)) (node (lf 7047028805) (lf 112161729380396) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 1044920335634071572) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1204243) (lf 3227975) (lf 9076870049835984470086) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 9371909845535072895004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912724066449) (lf 7822320306140008218676) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856946225) (lf 1130537658029604902) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 253979) (lf 3473791) (lf 253979) (lf 253979)) (node (lf 516147) (lf 139648580960286) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 8265096213702441074752) (lf 1827037) (lf 1827037)) (node (lf 16980549813) (lf 1098987171132375110) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 882795696851353733) (lf 70926084087873) (lf 8707655914397899292686) (lf 882795696851353733)) (node (lf 24741897609229) (lf 105562780467216) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613893) (lf 2080894) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1044920335097200652) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980976582794) (lf 3309861) (lf 8781587024572645507120) (lf 7527046286980976582794)) (node (lf 62125695688749) (lf 7379481341585722294300) (lf 62125695688749) (lf 62125695688749)) (node (lf 15772262603) (lf 9371909854331165917228) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 1130511268676403222) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645553156114) (lf 3391835) (lf 9445831973799331790956) (lf 10182981059645553156114)) (node (lf 9002857885867424759972) (lf 139648580960286) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 9372026952319524274228) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279995991999184944) (lf 1130533260654116912) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 990895282651873420) (lf 9371648630159615164432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1400987) (lf 1409068) (lf 1400987) (lf 1400987)) (node (lf 6510321749) (lf 9371864833728054919240) (lf 6510321749) (lf 6510321749)) (node (lf 16577781975) (lf 1153035864219058256) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13356032135) (lf 141304224555201) (lf 9445669796933746163734) (lf 13356032135)) (node (lf 130303739125901) (lf 117657408552976) (lf 130303739125901) (lf 130303739125901)) (node (lf 954875284611965060) (lf 6715398563727063498796) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16443547813) (lf 1130500273023090702) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938911367) (lf 3211569) (lf 9076861034940148318264) (lf 96217938911367)) (node (lf 132504104607919) (lf 7896026204447548293148) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344827885064449117683724) (lf 7896071250339426730030) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 891802896575283236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 3244397) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 7527082316872943042590) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364884) (lf 117659958689846) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856689) (lf 1130531062167699512) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6509813789) (lf 98965710602256) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 138550143057966) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 8855401037858544992332) (lf 16980353229) (lf 16980353229)) (node (lf 140753999134952) (lf 1108015258624950299) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 13624270987) (lf 3514795) (lf 8781587017975575740452) (lf 13624270987)) (node (lf 26941189316623) (lf 7526983236581629083676) (lf 26941189316623) (lf 26941189316623)) (node (lf 126458200121478) (lf 8855256905078282829868) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638257831) (lf 1130538755930636302) (lf 15638257831) (lf 15638257831))) (node (node (lf 5435957263) (lf 3506491) (lf 8781713136357328388164) (lf 5435957263)) (node (lf 12282405043) (lf 112160655638556) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 7896161322331974303790) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 1130500274633703462) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429642887) (lf 3309943) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 9371810767442782191646) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 7896107289032050409536) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16309182643) (lf 1071964473856475204) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517413499013) (lf 7527046280379342618640) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 131953610063926) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 139654083887216) (lf 17114587295) (lf 17114587295)) (node (lf 114852675792889672121417788) (lf 1153059509825962102) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 90119) (lf 9445872513900345131196) (lf 8559955859918876213260) (lf 90119)) (node (lf 125355869642884) (lf 9371720687753653223440) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953575607) (lf 1572928) (lf 12953575607) (lf 12953575607)) (node (lf 794705) (lf 9372026969911710318676) (lf 794705) (lf 794705))) (node (node (lf 24740957921293) (lf 3260681) (lf 9076861023945032040484) (lf 24740957921293)) (node (lf 34637770711055) (lf 8855148809891132719132) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416071) (lf 105564659515436) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 1130494775867523092) (lf 16577781927) (lf 16577781927))) (node (node (lf 663569) (lf 3473729) (lf 9445804930211334963268) (lf 663569)) (node (lf 16308920467) (lf 116558702215196) (lf 16308920467) (lf 16308920467)) (node (lf 44535388905489) (lf 9371909855430677545006) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773452463) (lf 1130512369261789222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 112160789856286) (lf 12416639157) (lf 12416639157)) (node (lf 6510256201) (lf 8265060184905422045248) (lf 6510256201) (lf 6510256201)) (node (lf 68727329300533) (lf 1130538759554515012) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 9076689873965052117004) (lf 2483134469)) (node (lf 1035927981531652230) (lf 8855247882485865283600) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8657575985) (lf 116561923440716) (lf 8657575985) (lf 8657575985)) (node (lf 1594336947366314084) (lf 1130494775330652172) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112709673787525) (lf 3522845) (lf 8560172052492199690288) (lf 112709673787525)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455614661) (lf 9298077842039919706156) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 1130534358286712852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 3457357) (lf 8781713142954398154832) (lf 10134659219)) (node (lf 134702322573477) (lf 94568603549726) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085524113) (lf 9371864822732938641460) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926084202545) (lf 828759098861748272) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 9298122870339612098590) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 9298122889031309770816) (lf 1827027) (lf 1827027)) (node (lf 9298262528114529304756) (lf 1044949473161969744) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 581639) (lf 17249067249) (lf 9445804900524521013262) (lf 581639)) (node (lf 59926403915789) (lf 9371810759746200797200) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953868503918762827780) (lf 139652204838996) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7852564549) (lf 1130534357749841932) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603750411) (lf 3260711) (lf 9076843016143592292400) (lf 25840603750411)) (node (lf 62126769446957) (lf 8855220867485170778140) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 98967723868206) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016382146554406048989228) (lf 1130531059885998102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 3162467) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 9297933719155262193694) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 7896071254737473241142) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 1107982275759226928) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 34636696838159) (lf 6715326490739862650896) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 138550008840236) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 8855392028460266979400) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 1130534363923857512) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 145140366753796) (lf 9482770506746634698944) (lf 9445525689442251440164) (lf 145140366753796)) (node (lf 130304007577741) (lf 8855391997673941401616) (lf 130304007577741) (lf 130304007577741)) (node (lf 1468229559387750471) (lf 8855220876281263800364) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7047274567) (lf 1130512367651176462) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206245908614) (lf 3473717) (lf 8707755023276515573828) (lf 783713206245908614)) (node (lf 132504104607889) (lf 105563585773596) (lf 132504104607889) (lf 132504104607889)) (node (lf 130305886871749) (lf 109962840309806) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1130531060825522212) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10256777031044682629126) (lf 3408241) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 7527091324072197799966) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839052823) (lf 7896161326730020814902) (lf 5839052823) (lf 5839052823)) (node (lf 141303419314353) (lf 1130537659237564472) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 6509797393) (lf 1179664) (lf 6509797393) (lf 6509797393)) (node (lf 16980091061) (lf 1474612) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 9372026965513663807564) (lf 6510338135) (lf 6510338135)) (node (lf 140753864818872) (lf 1099009161364930670) (lf 140753864818872) (lf 140753864818872))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 8707601870102859120652) (lf 1106053)) (node (lf 56628540203047) (lf 7527055287578597376016) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 131954281152576) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 9372081028500401651824) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 80999653353768227677749252) (lf 3244301) (lf 9445615762534310641702) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 95667980976156) (lf 97318524510375) (lf 97318524510375)) (node (lf 598087) (lf 8855301941074556616748) (lf 598087) (lf 598087)) (node (lf 13282160193960349040712) (lf 1130504671472320532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 114910844559503) (lf 3195205) (lf 9076734941847163109446) (lf 114910844559503)) (node (lf 64325255864371) (lf 138548935098396) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843385361) (lf 8855256909476329340980) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788374702) (lf 1130531060959739942) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1228948) (lf 3473789) (lf 1228948) (lf 1228948)) (node (lf 12953526453) (lf 9298077834343338311710) (lf 12953526453) (lf 12953526453)) (node (lf 189122443116616) (lf 116561118134336) (lf 189122443116616) (lf 189122443116616)) (node (lf 13724904574675183108148) (lf 1130517868967493702) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 70927023841345) (lf 8781713105571002810380) (lf 4630814725)) (node (lf 11611234443) (lf 100065222246416) (lf 11611234443) (lf 11611234443)) (node (lf 141300197695665) (lf 138552156323916) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 1130504670935449612) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3473695) (lf 8560181059691454447664) (lf 95118293049477)) (node (lf 8781442908838841073806) (lf 7527046286976412385308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1044949476249747652) (lf 131952938975276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 1153059503249293332) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3391829) (lf 9076861061328427384936) (lf 14161207443)) (node (lf 134702591025317) (lf 112160789856286) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653840) (lf 138550545711156) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129722695729) (lf 891809493645049904) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 33537050976269) (lf 7379400270195359711248) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564851) (lf 9372026940224896368670) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 9371954901322555981888) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 1071971070926241872) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 141304358904001) (lf 7674584207470803320854) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 9371846788543219826704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713432342661) (lf 139652339056726) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1130538755796418572) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879765196806) (lf 3391789) (lf 9445795912016963928112) (lf 9961448981879765196806)) (node (lf 11216124826914795126800) (lf 7527082315773431414812) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 59928551710733) (lf 7822239238048180518958) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639725) (lf 1153059503383511062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925125) (lf 3211625) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508519) (lf 95668115193886) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 109963377180726) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 882806692436803640) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 855771350710796430) (lf 7822131135164449013776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 109962840309806) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 131955086458956) (lf 15101305045) (lf 15101305045)) (node (lf 17249001705) (lf 1130538761970434152) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 8707745998485074772004) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 9298239956233342550032) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127008023060679) (lf 98967589650476) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 1130531059349127182) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973581) (lf 3211577) (lf 9445624786226239815748) (lf 1140973581)) (node (lf 8855301943827497320592) (lf 8855301932278463594524) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510062301325) (lf 9298077843139431333934) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574823) (lf 1130534359360454692) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671546515) (lf 3195253) (lf 10671546515) (lf 10671546515)) (node (lf 135801968320663) (lf 9371765731446508404766) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 9371909859828724056118) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 1130512371275055172) (lf 1990771) (lf 1990771))) (node (node (lf 1297089471254331408) (lf 138548129792016) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 9298023808193998979228) (lf 131953475846196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 138552693194836) (lf 6376054815) (lf 6376054815)) (node (lf 2089211) (lf 1153052355081388059) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204359) (lf 115457138711704186097745982) (lf 7674638245168773726220) (lf 1204359)) (node (lf 1324114369164140550) (lf 8855220860888101011472) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 17114325167) (lf 1638472) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 698136016963354636) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 86321394720907) (lf 3195157) (lf 9445669805729839185958) (lf 86321394720907)) (node (lf 131403519221927) (lf 109961632350236) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416069) (lf 109962706092076) (lf 5436416069) (lf 5436416069)) (node (lf 1621357445551800392) (lf 1130512368053829652) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 936845489248256140) (lf 3342661) (lf 9445777909713082318918) (lf 936845489248256140)) (node (lf 64325255864341) (lf 9371900838335818137628) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901350691461164236816) (lf 9298023803242437673012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856946281) (lf 1071947981182058534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1507476) (lf 3383707) (lf 1507476) (lf 1507476)) (node (lf 516157) (lf 123155906297886) (lf 516157) (lf 516157)) (node (lf 1007691) (lf 138551351017536) (lf 1007691) (lf 1007691)) (node (lf 139104664576181) (lf 1130533262130511942) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11074183301) (lf 70926889525345) (lf 9445408583757311688718) (lf 11074183301)) (node (lf 15771984011) (lf 9371765723749927010320) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231151792) (lf 1835104) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 1130512367516958732) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 3195173) (lf 9445624775231123537968) (lf 6346382602072256233604)) (node (lf 1450033) (lf 9297933718055750565916) (lf 1450033) (lf 1450033)) (node (lf 127557309112518) (lf 8855392013067104190508) (lf 127557309112518) (lf 127557309112518)) (node (lf 9224444023324234301610) (lf 1130500273559961622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46732801122323) (lf 3277145) (lf 9076870070726705397868) (lf 46732801122323)) (node (lf 134702859460757) (lf 123155906297886) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 9298122882434240004148) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 1044931880975925296) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 846763051944411276) (lf 8264843985735028801552) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 7822338331533634011208) (lf 1663131) (lf 1663131)) (node (lf 17114783975) (lf 1107999867945271376) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13355835527) (lf 17249050817) (lf 9076590800270807924758) (lf 13355835527)) (node (lf 97318390292621) (lf 9298077826646756917264) (lf 97318390292621) (lf 97318390292621)) (node (lf 117111747289221) (lf 138554572243056) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 747682759824424974) (lf 15906676933) (lf 15906676933))) (node (node (lf 96216999387271) (lf 3359023) (lf 8781532985775163473976) (lf 96216999387271)) (node (lf 97318524526737) (lf 7527091322972686172188) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132727140365) (lf 7527136368864564609070) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104396091565) (lf 828752501791981604) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957683957892) (lf 3342697) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 9297942726354516951070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 9298077847537477845046) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 936849887965347896) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140077751713934) (lf 9371657637358869921808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 117659421818926) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 8855392030659290234956) (lf 14832804045) (lf 14832804045)) (node (lf 17248985273) (lf 1130534364192292972) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 9076689887159191650340) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 6346391615862070296604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117661167575174) (lf 7084369473998944649260) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040927463) (lf 1130534357884059662) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473615) (lf 3391803) (lf 8707908145663846449220) (lf 3288473615)) (node (lf 3691421747) (lf 109961632350236) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 131953073193006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584177088541573166) (lf 1153011674963247140) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12282224791) (lf 3211639) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 8265006123018195828766) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 9372080996614564446262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662515) (lf 1130531062973005892) (lf 16443662515) (lf 16443662515))) (node (node (lf 1315079681447600132) (lf 6715389541134645952528) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 4362592287) (lf 112162400469046) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 139652339056726) (lf 15101321375) (lf 15101321375)) (node (lf 70926889558125) (lf 1153055655428358260) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 106501) (lf 9445881521099734106334) (lf 8707691942095406694412) (lf 106501)) (node (lf 100067236438150) (lf 7084360451406527102992) (lf 100067236438150) (lf 100067236438150)) (node (lf 4362575929) (lf 131954818023496) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 1130485979237498892) (lf 876645) (lf 876645))) (node (node (lf 112710479093899) (lf 3326231) (lf 8707691961886615994416) (lf 112710479093899)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047094345) (lf 7822338316140471222316) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 1130531059751780372) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 3260743) (lf 9445804931310846591046) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 8855446047466539712540) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353741) (lf 112162266251316) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202601) (lf 1107976778201088038) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1286299) (lf 3506559) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 8855392005370522796062) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 8855392024062220468288) (lf 1810643) (lf 1810643)) (node (lf 16443547861) (lf 1130537660177088582) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 14167680482238421270592) (lf 8781442890692871716878) (lf 1105927)) (node (lf 26941055082509) (lf 7822284257551779889168) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412161093) (lf 117661971955796) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046286980775231620) (lf 3326245) (lf 9002947953457562779696) (lf 7527046286980775231620)) (node (lf 35737416622097) (lf 7527055294175667142684) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 891797948437413910) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981059645083369476) (lf 3490139) (lf 9445840980998586548332) (lf 10182981059645083369476)) (node (lf 9002857885867424759956) (lf 7527046288075924013086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9372080995515052818484) (lf 14430134419) (lf 14430134419)) (node (lf 111225344864161882050265136) (lf 1071953478740197424) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 8117414155484147122316) (lf 86871082516496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 116559775957036) (lf 2056363) (lf 2056363)) (node (lf 6510321741) (lf 116561655005256) (lf 6510321741) (lf 6510321741)) (node (lf 16577781943) (lf 1153059507275825232) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 891803995751956615) (lf 17248952545) (lf 8707908120375079010326) (lf 891803995751956615)) (node (lf 103915728511141) (lf 123154966773776) (lf 103915728511141) (lf 103915728511141)) (node (lf 1026932878649892996) (lf 7379481350381815316524) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 1130504671069667342) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 3244337) (lf 9445795916415010439224) (lf 6420178585566483398790)) (node (lf 132503030849681) (lf 9297978754052024352796) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939109294114947084) (lf 8265006131814288850990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 1130512369127571492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984211) (lf 3162479) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957927) (lf 98966650126366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 123157516910646) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303419347153) (lf 1062950677531951160) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362330129) (lf 100065222246416) (lf 4362330129) (lf 4362330129)) (node (lf 12953559197) (lf 139649654702126) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 9298122895628379537484) (lf 14832738461) (lf 14832738461)) (node (lf 1153056760913526968) (lf 1108015261108060268) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 7453250302387237781643) (lf 3547567) (lf 9002947946860493013028) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 86871887822876) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 9297978762848117375020) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130485979774369812) (lf 16577847527) (lf 16577847527))) (node (node (lf 139277) (lf 3522875) (lf 9003074065242245660740) (lf 139277)) (node (lf 12148170899) (lf 7822338307344378200092) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 9298113871936450363438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 1130504672680280102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429905047) (lf 3342711) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558581) (lf 7527172388865490616350) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 9298059838636526469184) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9224480056519836713138) (lf 1130534361507938372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 139654889193596) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 7305550241306580729868) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))))
set_option maxRecDepth 524288 in
private def p40514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5e08f834d042e05a446392d592c222721a2c05708f10d061a283a706814b4e2e792d18be6184a8d1c05d23454b3e0bc85fb0af54b360a685db0ab925de31387ad129226144bb52cba592345c1eb8c6aa5930f341e383c918e9314e62992c7907620d462d4c5398a620bc62a52c58066080a961c52525551bae2e786128dcf1bac31586e6a5831fa42e5808b24321b0c12792bf931e234e4b588d2a57b199c34a52bb8f92420a95cc22905194ade32f820aa56b154c2dc52b38d5a1c2a958c075016d4abe3eb8618a55b103c1b852ab90be1862954c65709ea1baa8adc28d0fd6456a94cc90112ad233e94c88cea54f4a2c34c50918cce19a484852a5804e091c0fc52a380ea038a950c07501bd4a7e03a80baa53b01d400d529b8ef60c2285cd0bb217a1c5c85c523985ee0e8c91c8986a533262c4cc52978d0e089a94ac8630c314a4e071822f00ea09da30dc5cf0ba2118a30cc61b0b3a1862948c9a111ff0e8c48588fea51f0d5c946c99b11d72604475528b929a48c423541bd833e06f2944c5f70c254a1e03a80b8a50b06940cf80b8a50714e43bf5281923649fe4c2896ea4fb01d4070527b90361c2293cc22f003549de2359275a4a201a2939c04724a949c61a78216a4df19d4235524385aa490a4b8c96112e149b61d583bd04dd49ae3418634a12701140239092a4d30d4c0309267842e49963888880a4c707e4930c065116f22dc92fc985110549764a888df92f2237a92dc69324b3085492bc7111299236e4c188daa4ab11ac929c06524a32464927c983110149364d381dd137d492e00b801901c149264c68931930224c2923ca431372076c4e952458c6a1fc43bc85b8a4870b5c920c9a713c2076c4df523f85c248f64f18a9703ce307291dc03908c148e64cb88f4a46f0fd42145235879a1fe2919c8b52463260c48c522f8b4a16dc27c522d869e2fd23fcc7e90ff148ae0d489a6a02f03fc0838105202d48a60e189bea44f1fa41e987f8a44b1fc491244958c7a125422452258eea16e2015c3130c7e00ac0fd52238c7a126434a5221870223044c188ec818317f420c8824817b02f400880c0a2c710448b1521f8bae113427c521d881a1fbc3d8884b104548661eb86c30ff9074e0d081d290171fbc20685f510a2208c33f83e10ba6202c2c8c6ad242513862fa921889bb13742c884e0a4371fb42ec879b1019454e2e586bd22a548663f78851242f103441252158bba202a909c7ed1012202c3b986550c6910ee1978208887310ec1d2843890df00e422e486d801a21bc43652118d66130a905c05b2415483e3f787b11046169c3bf520d85aa461a905c57523694826328845aa40f194c35352058b16472c44352038e464806331869681cf039c10f51ff8c7e07e2073c17701cd47f63448222a3f70d8c11251f98eae1c3a478c67d044521ce331871f0d2d21ae47688f110d621cc4ba895323ef1ebc3108694a3eb1e8c3f151f3895647c633d847aa3df0bf41b951ed8cb600ec12f8335041523be8eb88ee926f21cc49b858a904f1fbc41351eb92a647a64b088f0a3cf00ec00d51e5864e0cd41e151e38a86162a8f0c4a923a113ce32b84f308c525ce116826e926b00240008934912f261444b495f9306257a43bc87712e539de73b8e750b71477e8eb894ea3bb197c01d845ea3b7250c48a51d98ed20bc249ac13f126a162a8ebc985116d47562b1858aa3a712ac8e8c67b08f122fe09483c290f321e445f407f834a01fa8e7c293051e0f0a8e6d1930895472e4b08936a33b01f407048a9a33a22a28e4c681238f1a2415651c5803206228e1c6ad0e1147063448478a37f1a1c11251bd8a32184a452c5d5114946ee1f481baa373051c0a8801a8377176c0dd51b78bae156a8dac68508f946ce344847ca337067c8cd51b18d12089a8d7c3df086d46b62e8851909f146ae488888f92f2223a8ccc19f233122664b0889892bb25e44ae51a98ba213e249ac935112d469e3f6880aa34b261448751a38d1208928d0c44912ba25e4488519f9316233a8cec997130d463e0cf918ea337177c8ccc3df0379465e48a8943117946564878935930a24d28a2c5df2289463e2f0918e90431fbc4105193921e26144a7519183420694070518f87da06f24b2c9650e81463647289811319462e11682ac932b18c4319870892d318a4315870892cb26544cb896490f721ec4b4517387aa45ca8c4d14b130d461e1ee8430a2930e3c8a4518586f6460e1db82b4a30308b413a517f9182260c486517d87520ad28bdc7ed07d61b7c40651678fd2459a8b4c3f322d122864c588a0a2a345b421448e39316238a3a2d1510e8945e6340917780b611e28bac6bf049d45ce2e686bf0ff945c617e916f845a0f8c1e1516d931224128b5c3e50296450a8b4c2f706ad459e2e687faa2cb054c0cb5163834205dc0e951618cb611828afc8b50e23260c460470f8e1e18bc38840e581ca00540734909934210a443fc87f1211251e43589470c4d456e8ad8816a2bb05ec0ca515b933a23664b588d8a2b30a344b288d7932e235a8abc127003507560d081d4a2ab14dc2ae51538e821ff48a8c9671313262c4c4514f932e22a28a6c99f11632514458514b932e26528a4c3db0861451e4ca8997120545160cf80b5114b0fa40de487d90fa22920ddc19f029a06ea8a1c19f0375) (ReplayFast.packedGroup 6 0x2614487934b0f9641fc981d303260a4d8a2bfd271008e15fc840936920c64d861a7933b1196240449193728aff4e1c831938126c219d402380eb00ea4dec033801d000a00842bf904922ae413a9c3c679008e08941a3836f2566413c48c891f0ace260c4b08881113a4bda9a7c34f069a4d3c84053858d561b1a9c1c03122ad4e0607f900aa69719ec012934aa6ff40e49bec29511e14dee444894311924de610a827b01c54dde1a992f1263b4cec98e8920a6d349c4478829526c303d481c534d8c9a00d4254934389ea117a997c56d0b7115fe022834d0ace05a444e89610afd4ace987907d24eb19b42355271820a419241fc985121e4c12034d07900d220fa933c6090b1901a6310861d24e241ec9a1908124ea418c022926720d21f6c3ec932f210641fc33d80690c8e222c444906d1202250c254897f119211ec10a856304f61eb4407881120fa1d1c9595267808a0d3c9335275a68649d49b49068a4eb19f41be927520ea01ac444894311e64d34352847b044a4d460bf8194a69b19f431b82250d4e0d1c254838320da4d843ea864720fd139e27385b8a4eb49d49a1c6370cf21f2c83f864700d641b4445890112724d0c83a84a926994d0e035861d2686418c0229310a68701ac4458901124619e49a19075008e4d429bac70926831ec431a52718c421874320864320fe41b43e587d9210241a4035888b111224044a1892312fe23249b9907509524d04831804524e14d0633e847b0ac64d043d75373808e4ca29b8c74726a54dbe25486a6a6d31f6483f90810cfa08948fd8347209e4cac83a934b00864da2995c67126554db62b1847ca6d724044bf4915930a25243134877928625f23c5c0250a924c143c58877122925d64c18974a6d300949b3d30526cb497c03153638ca241b2995c0470ace11b448c891f13062584440889d26554cb603a810b01c54cae031800502d125be00c80be907f41e441f864d265625bc83487d920fe4cb4831804500d2220c44589851202243c49c9302a65b19ec996496f8c9a01ac441888b111226144808943121e24e4464896f20c60114981907f0f964d7484053038cf64d34254906d004a4c0a9a6c47b269a47524b7c67b12de08929a6c543269925be0358889128623cc4418985121e19ec3268347070625bc35384a920da00949b0844b0a921f5483f5361884a420a9a1c06b11062614487867b268608929afc04526bb19cc938535b8d5a1b92035c069000201aa9acc36504494d5e012844aa65741d4023932b20c601a49aac88b1202248c93753538d5a1c32995d32b20f14d46112932921020dbc82793458ace11a29a0c347044948ee210838292df1d643ae90830846419241fd07920f620fc9a29063008a4d048348069110626144b787db0fa61f64841908120fe1dc43fb878b0a8615242a6906d247641229a0c0450cf601a44418889130a250c487896f119223cc9a8834d069e413c840857526814d4610b83810c4a19cc84087cf0f96420c83f87f7062e1e2c82485430a9241b491dc4a90ca248ea9a7c575209d4d1633d9345265a41a29a2d07b268a468a9a6c5490a9a41b491d9048a69308d41e153458cf60d1c9a2904f06d20db49a4934ba0da12a423c5349804a4d24035925fa4be243a9a4cee31dc2009422584490a9601ac2a184db209222248058127128600c4479801b070201dc18583c3268f06cc0ab5345868e010c03488831116222444089851202250c4c1890f127223cc44d8383268642042b4858d03c605aa9a1c67b0f824d063e5847b20fe12a4836933f804a4c1299ec1c3207120fe41f9078a67719d410b53398cfa47ea99bc42305a14cd61a69267a4ce01a2999c27d042920fe41f87d3265d4cc613d80e8a65f41d493ac047210249d499449a392424c7410a483fa0ea41ec99590630cea011c0348883111622244c289011286252449189a311924ca42368217042a42042b1834704f620fc3e790830c32182460e483f8cf241a43e786a50f96420c997907f0c1210943e387f7101e20fa997c6330ede1c3431386ab20f94cb61c68224a65719f483a804700d2222c480892312724ca4840932b209e0dbc112532ba0ea4ca484085670b1a18243e79082a65319c42b2846ca61f0a5c4785091a12203d4248903900ae41d2848c03f01ea40e402a805700a6424483a930f209d4c9e20c85fd03a54c3e2b3930f08d94c964aa8694a64719a41a692d924ae4c52990c26504ae0f0a98fd1a512354c764a188c8a63716a427b5319804a112298bc00f002a18e483d863d04ce41b427a80baa62b18e434a53138cea123c81c80f524ed4c464458901124611aa987c69524622532986c0212092049c979801d01ea4a7481c530b84ca4c260d992b0a60f09fc10a53058c8e4c0e2a4844a8aff247c234457d8afa169c2bf530180ba470297fc5370af54bf63b9865b0c694bee2a5844aa5f312944ba889b0cca15a43d786210d2a25544a1888925ef010c0b4800500cd4bd61a992d8a5e7008c00f900aa5ab11b40b392d5123d4bc6338856b08d94bbe95e804725db2554975c06706f3250c444437786ee0ebc1bc52e98092070c0b352e78e2a25f446486210f5a085440792e584f61c3a971c34f042e495c34b52e18e1a1c4c4238822a5bf231496ec97911254b6e10a926500cd4b66334804d042d)) (q (ReplayFast.packedGroup 6 0x199c98852d781da0192927c05906de4a5a848c0eb10d641940349317212147de3348217119624048bbc95712fe47da435d17710d64b5c8278069094a158c9279075276a4a74831857521024ba4034866911162224480894312ae1a5434b920325ce41f296bc0690ac6493c83a929d20c64ed425292e900d219a4252888b111224044a1895711924ef497a92d721014a7603484a523464ecc1a3929d209e227e480888b113e4bda96bd3a50d2d4a764bf895700d20d1c1b290810cca47da435d1770ac6493c83a8069094a41a494e904f0aea420443591a320c64d3c96b486b80d2158c927907520d24a74827857521021994252834710d54b5e332886b90d648ea94ec069094a010c94e93c320c54a762b1924f20ea01a425291a325d20d1c444894311e648ea0b5c043277605ac96b524f80d212943338047271e11b28bbd29d22ee493a9dcc18b209145de9da8069094a4f0483193b922ee23029dcc0690cd24ee49de847ca7830e348d153bb8042019a9dbc7d72105493e94e8069094a41a4927904f00b64eec02d80692416420433291b320c64b8c39193c0a5f301ac9868066a49f01a425293c520c6468c9db834721024ba492792f8a78b010c03484a5278719a40829334a76f1a149db53c1a0fa4efe340847ca753159c236529da0ea011c03486670d1a12dc2528c1b0ace15948279081253a412401092ef00ce18ec445907f12021f244ab93a8a53b01a425282b7024e04144f181190236014c018929ca77b1a243409063260e41f29ddc0452366418a9dcc06900ba015c83193b120714ede02e847ca76b01140219063209e4ece1b191a2a76319a499953af8062006a9d6c05708f94eae31e86630e461a4a9d4c6970e6e420a9d3c63b25794d663439358a74b01a438a872f0e6e1c8c83d908320fa49ee356927aa7471abc2dc4891a49e22429d0c10500c94e7e35688010dc14a6644592990d254e5694c888aa71f01a4248891922ef260c44092e8a0f31cbc34948c7a4be019a034d38f00d211fc83c867b118e45da96bc11f02d1231e9ca804d25ae41e43e990810ce60d4c3ec907f0ee215a43d7897b12c2231c10b532fa4ca01822b8c571265d4e7644482cf128623829cdc67b273311fc23c5177a2ee413a9cbc05b0aea11ea9cad079271e19ec034847f2722418a9c9c5d70ab94b5e9c9906320d24e3c034847f20f201149ca800f00b6413c1a69397210219cc2b4849b26d24b5c836907f209219442ab8460a72f4e540079079271e19ec034847f1dc63b8424d906d0ca2118422f85d7272e15b42b887b30b7212f431a5397a71e41e4034847f27114da6022867326d14e569c7806908fe474483c5393a0f24e3c33d806908fe4e4602e847892b726144ad538fa0ea123c034538d869e48849ae538b819a4e1e4c1889092c7090c32184db2709236e46d82ce9237006407448f58dea232c4808962913b090c26d80928017002c0b24219932e23d41d1416b913a25844434069a0f201a401f891b00ba016c02b9063209e40e49c387d30fb2420483f83530ce615a43b887af12f625fc4b08901118e221c44f821902d205ac00280c500c54e1e02e906300ae40e402d904f007e41a41a69387042223044c1888101ea01aa9c3c05b00ba418c834803f00ae40e482793870ce642041a6936320ca19bc83e875104f61c3c3dd8bf8a71319ec23a538781ea4cd29b1c0f704fa01ac9328210a65710344278436a4cf152c016813e923741e4034926720ea1f6c3e990832102246c9b9531d8a9a162a989c6b50e194ba6082806aa4cf41a483a803f24ce418c974904f00a641d401f9312a5d3159c98e5267a0d200fc02c8055209e40e407a90750ace4cac84087cf2106499c00292e90c12227c9b1858ca4cf159c031888b120224e493353818c9a4dfe35687470dc94dee319870ca6570d44995536b869a4cea9b4d35d0ee21ebc9b588ca8ac31f041bb455f8abe167c2b0536180a24d8298ec675069a4c729b1c90112714d561a68675009e159c98ed31d08d94b563e0857c9127012c2b381c308da4b5448e800b12f2224c064534b819a4b7448e53438bb606e2938c62b0e1925261db82aa921f4a8481c48db91b6230243bc90d0aff260c44d4069a0f201a443b867b0afe18dc4a487d920fe1904323907b20da12a49a6900b0202243c8324949a0d221dc9a5867b0afe187407a8105207241949b1937d20c6019c444894311924d7410b9081269e1f2c23d907f0952191c8364933869a085a43bd075008e252483a887720164bcc9a14877a0d241d4023857f10ee413c082930d24e121de31b861d0ace21dc236908112321f2c4c1907f12661904323858b20f641b42a1803509ea118a9a1c10124e349c48325303806a4d0a43bc6210c3a15ac9788351124221dc3d752b385220f0a938c04700ce49c444590631202248c9595271808e25f69aa806692931f4c84087db21064ca448dc5651232260c4999266921f1d74353457fa4e24d8c2bf90690fb61f4c3ec9083210241fc3b8891b20ea4d2c033888311162614480890f12724c0a48dd3290aca19c448d8921130a250c4a488c912fa1eb4407881120fa19dc987875120c60854313827b0d521c2a9b1c04500824dfc831457f8afe41d49a580671112250c464936321024d749b49062a6c7222c48089391106) (q (ReplayFast.packedGroup 6 0x250e0289376928301449b5493d8fd24862405c80b09c11ffe3f487fe8363066c0d8493b86fe45a20e4c19d0391204e3f5881290331fac40c48158fd62052494c7e922e51fee3f487fa8ffb1fa43fe48178fd6205a485c4992091229e48588a692032514494488b9202222a43ac94310e924864a18920924f25ac493412593020492472c98111c923de4c588f690e3262c43849259316249247cc99711f123a64cb88e8925725844bd48fb92f224aa459c979116522364c2888c90d3260c43446279296189a2cdc9410b3523e649d859a91ef24f42cd43a391f20e8a44ac8fb074521c647b83a2824b2254092400d90e20032434c869001921d643a800ca54b18cc37152a3833e4d0a94ec68108e949d60259274a52f1754944528380a24cea937c48f26e549663f89282a42f1914952521580a249ba906c7ed242947ee204920ca3ef1fbc90b51eb80b247ea8e7c67d240d22960cf88a48263068c098477f8fe21dfa40fc7ef103d208e3f78822904b1fbc41241b7833e06da0dcc19f037106fe0cf81be8d6f1fcc35b48098fda2022403c7ed100d20163f6880483a306840e841d78342075a0e7c1a1039d20363f6880ca2cf0f648b3488980b222228dfc685272d46d602c9338a36301549be40c18fde03028bdc05d236145de2ee917aa2e313b422f5091876e0ec41b950838a6e15da840c48d182d41fe0b7801aa0fb034400d48c18932230283dc79b10cd41d631e889b8cd2226c10b427986520f0a139c273075209e2836d305232a163a49fc7170d1d23f62cd83a311fa24fa3e2c4990f8941a62b18476a0cb108c39b838323d61a62831c06f0199413e9b6858aa09300b43e25039803202da805c68108f13b8e35686e09dc34c7c2354dc18cae4c0a5fac40f22e123f64a288fc91972404465497f8b3e15da4abc683044924e6014808b089124be901827f24b11eb613f872324b5188631087ac921f10741c248ed8d5a18d2460c02d2446464c3e2489fa6ba226e92b869491130dbc8df487386ca1a1c110486b844a088c1af91ce80d301a4252835089cf262c497435191da418c022806911da418c334889f10e624e48248351209e15bc2b984e725da01a21a8c35111da418c034866910d64194976906d11121a5434b93150c6e18ec38a907b20fe420c9798bf500cd2226034887311da418c3348563129a25544c1894311362304444821500ce01ac13d800525e603ac4878166927321cc1a8889f11da418c03486690ac64eec44589011272255c4bf931d0b1a1a5434b907f0c423704827857521021eb441893b69b8321cc1a888ed20c601a49dd888b1202158c49c931d20fe2fd6444894311924bd43e6908091db227c1a888730ac64a723e2c63d25f50d46439856310d64194034889f06a200fc02280430082418c82790390d1215d414a9081044e0d1c0c391771202222c03580eb01fe4a848054351913e01a443988ed06a215bc2ba85732102199497684e7a0da139c4aa894311124c32273c03900d23b8c7708695262a18dc31d907b20fe155c23184f309cd0d46834889f00d221cc827835121021f14238805d20c64d3c3e08bf48f8b21cc0349069113e413c1a890810d0a21ac8328dc120ea187433186690d3241f48318715052e089c3e2870ea0eb01a497692bb20d93706034904f129a25544c18943118222249c7806700d64a8c83148eda0d2227c03488730ac641249dd888b111224044a188c911da15d4840935d22ee418c48cc347234523b6439856320d201a482493bb1102260c44d88891286232444f886b20ca413c1a8938f02d6047c8409063068e059c02e9297052a4cf244fc06910e6158c3469075096e199c023846d25da248448c906d1286260c4aa88810d2a4c54033863720f64c0c979487391da227c0c58dc12102227c4769049212241d49d99063008a227c6e090812092424483a805b00d2199447693bb111624044ab86950c7641fc23e868120fa21cc9db508380d2099c27a92a90dca2004356908310e641f2848c047265249449dd4dc1913e23b49dc88ed113e01a46e090750d0a016c3e691fb20fe418c31d8669008a1a549ca93ba9b83008403492ef0c764b9a44fc069209e010c44f90631b8242042b4835323ed370682788ed0086227c83192f900d6019c9799091209e46d46e052f980d219a444588891202250c4ab88c90d2a4bd431d908125cf1f3483f489f91da01a434693c1113e41d2476c06920d24b9c991805b277a418c334804511da420434292f891db0114034866910d641949ae834f25c6232c46087151202260c4ab888111da4c54033806b070641ec97980eb27854be603492ed20da4aec4aa894311124be2976c02525da488a9e2d2250b7204bc2a052a984ce4aa2991d06900d221ac832904f00864ef48318669266a0d349c7932301d6232c460907b1202260c4ab888111da1a5c03383830e2a4bcc9e1c41d04ce0bca1a8c56906a14a8e97980eb10d6419407a9039052a4a8a9ded2e7276b01748d952b58aaa4ad295dc0690d2a4c5431d907b20fe4bf4356907d10e64aea973d075008e370482792e7261b019c035930d01ea014c81c4dc1a0ea01a4346889f896e159c6e0435186a2227c8bbc66522ed4e962a7844aa71f19a4499490fa1220704062890ea62f199c2355311a4ea0a244d152e780d2) (ReplayFast.packedGroup 6 0x4e1c93a911b00ba23c413d80cd000624b489d93052202194425488ca925b03e4035888511f644dc9fe87d50e4a44fa465d31f13c5182e89b80450cde182c82280f90512085446292dd019a000c250946e8c1744dc337860a912309ec4d1460b8216041c2508075008a437499a806b20c222040298711042a09ec06f819702de4eba039d129226e2244039842b085e44fc39281070c16232c84d8045125a411408593fb13c524b6337892c919746c48da904520c2073c435c1c3166101ce8948891226e3f8c7ef807304c2099484380231196426c33e91b110d6411488d80f92899232e894889100e60984843802304760114a2a88938046220c8eb81f90c92518a039c073119651c444992db213551c600e8023040e421aa2ac10700c9232e4488073226e3f8c7ef86290ca6421c01188cb223621ac84d946f208a042c35082f290d701744354891892e508c067c651220101ce0399455210e008c465911b25b6426c8d891b500ba411483088f1008203e413d80671122033a96dd137008a19bca37904502160ba413d92daa8df19bc02280f9038f0a240b4c06524ca0852039c3c5001e007401a803300624404843904d0c96232c88d867b00e6426c022946d00cd01ce3258fdd1fc246c44788225236a411413d834720c2010407c811f00ce220c44091a523ae21b42bf800b0892112c0fd807300e205a42f781c709a2151c18888fc919744dc023866d24e611ac07580f912460ba482288cb04f646c410a909aa8db220c8d292faa8d704443b482f2a8d34334a33d4650ca2508aa32c49b22015176a28945d2235518e3ec913aa8bf19eca2f810301da44a4822946189560d12a2fc04500c6220c8d2945da3a644a4a2dc4d5275151668d888f1208a09ec020806f01da018c9c5d38b11014e969d2913aa84711fc24784a1223644a433d9422a8af01748e8545584be0cac10154538952117aa28c66d24ab011c00f810324a950c623f848b090a50c2a26c0412899224e8d890450cfa44dc7f18fdf10d6017488d8893044203d4822804128a20444894848b289951461c582e8912744dc8d8904500ba446c33691b520c219f413d8893225203e42459275123a4b7406748938ed21a9c23f80f51125513e1309440a89b494c93a4269865609a2a25c8fb0a25512626a8c14804f009c11f81f8926700b418981fa809b013449954478cba082292ec2cf24ba1a62a22c59d0af5510e0b98130a883194c103543fa3ae503a243c487182d01264aa8698801701249c3857f00160322a1ec5a70c2550ee017864b25f60c4c48b887903f550e60d489a8a86f50cc0fd543588fe50b2a19c8ef070909a61348202a86344a4880865122e150be2b3848708d950b632581f9232e112a5fac67d0ca60894111820917ea081aa15c65f041150a61ee8431284f0ec413a400d911e0032a12c0cf20c1508e3b486a6a843197c10353fd81fa4ff2a0fc261040d24de49b891ea45740cc82681b701de48aaa0ec23b04c247fc8434899913222eaa0dc14b07ca177c8a154198c7e1a529fad0cd053a4cb2280c045277513ee27d85a10a014f4633a805104fe268a9d4c02d27e94de633a80510e224de2934c6d90ed924ae333848908d6247491888fb129a4f42113c2a70d06089a489c2a724d1059608f8164809f013c9d447af8ee24c143d7892b1225505e1c58430a82b0f0c12ec25d26971ac4a02404b809649d4140934aa8270bf419d4235846a18d2a08d1930d31503e4a7868e8deb0a0437a540d8aae118aa05c2811421502631786e0a80f1ad4a02c0770471033e02480cea807464c3475401881610da9ffc8fb27fb181c28a51ab8c8601bc0148243012646ac22453fb8d4a27b2067c1c3019d4fe62698494a7ef182c28a53f58a96111a9f9c42f05e54f3e9948565279d4fc64ca87c6a7df174c40253ed84f60bc29f5c3a903794ede4b58739276d4fa60ae886ca7cf25349189214a76f1c449db53e5883217f40ea53e38c7a1a529f0c5d109ed4f7e8e5858ea5fb1ab497e53dda34a253c91153db8c761a529a1c02926854f6639c8698a7af191c22553d18a261a4c26293d0a7ab194422f53d387be450a9e8c63708bd4f3e48f91cb0b1947362a591cca79b0c0c09853cb83d226ca9e4c5df03714f1e30e8448a787156c2d784f8a78316a430953bda3964ee6303858ca76f253434cc6990c3a1a5a9d8c55722c14e5e2fe81d6a71b12fc03f537d9dba3b7c2dc5185881e46129bbc4d508914dce30e846aa6db1d1c35351cda6d218f401691cca6d719a410a53698c7a1a4a496c2890a2a0854465892ca69f1d44938534389aa125299ec7e70ee61f924d1c9a324294cee31d8698a673195c22f53238cee1d34353884912d14c7e16f86a6a623025c00d530d90ca10e2985c5f703a94c0e4318438a5f3212430c52f3868e1f1a977c5d503714b9e2fa88490ba2185a96fc0cd25be0852971c5a70ab94b0602592150cea09f44d152bb8a96163a954c29724d31a0c11152198d1211ea8bac0c710d945ce02192688f17126c3c551698cd24b8a8a9c04525b541e624892eea0931fa48a947ad8cd21eb24cbc63920f1262e334892e913f19a444f49858cda4c424c1c045271926061eb92c092f70f5c8ba4979891a4e9a4b5c0412761258e1a7936892c31c744b1494b808a4cca4a2c10b2615)))) (q (q (ReplayFast.packedGroup 6 0x155c4bc913a923b011c89b8001225e198c39080732862041c23586370c7a18ec010891d220244ec82688fb0aae144c2628462a863011c89b8001225e198c03992730c6e18fc0849087283e4332039c6630e424a9a000c073219a0414000542d8c964bea96dc64b089207e4262823b253d145632884ad27050006000911b091e44dc000911b00e6433428a93d12135145696d9101226e000488d866d0a2a3f8c7ef805527fa421ca12c02324e54ff601d8bf4a7f700e49d85383806a45c296dd1370002446c336892d804a49ca000c515226e3f8c7ef805704ca44a4496800100860114830909b094201ac44193fb234a475c88092db210e2fd401980372066517482652db84ca44a42508057263e4b6c819904d00ea4e0a96dc0210c9607ec499831925b54fee02b91e0a75f1924013492d8a2a09948948057094224b4012938ba3c24402496c0651102221438888df12594c1e98f9100a5bb2fd4843492da26e01cc86692552136145402b867b125a088a92ac66f260d24b603990cd226e145413291290e5209ec1688421084e43743ed913e8a2b01cc8669137208a0a0407b851521ba24b438893872562426c8da9424925b145486e86ef00e6433407b804111020182377c01d00460084843904d0c47194c19682088a2b01cc86680f7226e49548198515003a008c01290872202194c311888100d611fc25091712251188e3889231256224b484d911b00ba478228ad255206601cc86680f7226e0a040208061110622048eb87112462257c958909b125a446c28a86ef0c461c5439391cf227e421c3ea8899227524b64969274a56319bc4a54899862a2262377c073219a44dc14080f700820184440888511be1be428a87110dde4ccca2b909a8df310841684515808201cc86680f700c244dc44288fb1106469423f84ab095244a48808729260a145489d86050def1f5489f46238dee188c37c525580e6433407b91370502010400f806f2716018249cc05b23a123be26283238c961122132c67b28c1071e337801f01da071a039c07321ba099489484a111de1f6c89f86050c323072039c07320660994894810311de12844f183230ca244dca28911b0cf61a9c3b382e7227e109460148998c9207ea191d1292066440427d849728910996a33807320660994880865125ba490a132c0732066007c19188c71132421c32588ef0ed201cc819801f06464c14132913b1106193c8eb86a703f219ec49c9255223523be44c9087256223bc89452b188fe01cc819801f064644dc08180651106469498f92b122014c7e325937691df11fc98f489980e640cc477889925bb19ec96e48998ca6226489487690d4e226489488ef263f01cc81984ab25bb446c07f9254a5b744ec3ec90dca4ab44dc33680732066476600f92729133476488088ef113201cc819801f064644dc281810309aa13ec03289e511060b948d28c2d08921c94323913f0faa44ea8ecc8ef1132194c0399033226e4764921912902064954958c4a928a2446a92ac6a705ca278a921c769095a1a9a8ecc8ef00e640cc19191370cc219ec33e911b213626148229255225212b408780ff13c523be3299422919719ec35348998ca601cc819801f040e003c44c909b2846516244cc653040e00dc826803b2202003c008820500e640cc00f8323226e13bc86e9423065e517c89d911b0c8e153c4c2844b208a224e486891726f2222c075806489df0df40cb4293821e0bb2132c01f00ce018423f848501da446c822867b068901ce039801d0046513c843407380e61da4191913709de426c33782651102019c23f892d223619ec1a286a7208a194c144908711960852132d1370cde0a4c86e80730ed204441918711009a0854830827b05120bb4822826104ca014c94944ef852643740398769064644dc33e91b1208a13bc0338881110e48c48f49275223612ac8d191cf0d4e0d1c843864f07020c5489d44ef8cfa11fc49691cf0d4e446c84386370c9e468c89d8347062a07ec215c8ef07010c8e0228041213646c4822429380e6519c149801d006a00cc0189101210e41342a5942d047610aa149c323209a0084039876902220e548ec82f304760984277908705260a6484d9045008a224c299c0f500c113be039876902220e541798265248601cc2778323209a00843b4811123b20bcc11d826104ae22648439061236a426c15a804511264a1c03385d508fe14ca921c323209a0084039876902220e548ec82f30476098412b9087113241848da909b056a450c0228893250e019c276946491330984843823b0042047c3ec913b0c92153418c81f9113204fa4d1c54b28590c8e1ca832300e61da408882f304c2421c0119145047606cc0dd818b20c2010c3ec913b0c9207e445e837900ce11fc24d886f22010c8e0398111226e062c8308043064610ac11d8261210e008c3ec839522764764324827b248607e407a88b5208a1c448d8909b0cde0852215c39528d50c8e088818b064651ac958842b039d0c8e0888fdf1fc6062c3b4823b04c2421c011839523b2105499081cf03a60c8c09492870bee055c27685310a8650d488048cb804623241bc806700c211fc49688cb223524b6a188485006a4402465c67b068a182e07a904480e744a489b80730c16426c33e91b1208a010407c84a100d6220c44091a52462) (q (ReplayFast.packedGroup 6 0x33c8668001047244bc3a7874d225244fc000826921ba1a0c190822304f61bbc07b80410942019444288df084e0b42190c26921ba03dc020805d22360a9624586ef054a0192134c0f70082108c134805d2236122c03582a5910a23ec9fb426980021a0c7f18fdf044609ec16888e106f2018400e802325b908e638a80f700021a0c0208239064209a48438023269d09a60008683044a0d1c1348033007640cc880849d0c7a01ac8328883227e46943a99343225109a60008683044609ec38a8269223611e423f82a486431c5402e911b09220a96024806a84d31244333806b110a0de446f8955059e1a4c11d8637040d08e638a80f700021a0c0208fe31fbe437411c82212346089415282a12236005c007930f210e4b5c1e18321061218b41044239a1ba1c5407b80010d0601047f18fdf06c60d841af9061047209ec150821b078609a400e9373210e00cc01d803720664404826806f093a047c032886d11054dce00e934fa61e446c23c847f065509a686e80f700824b5c88d847908fe09a4843802306570194024c379009109a607b8269065640cc101816704764e72992c8df059d4b5e020930f210e09a496b9032a61f199c248930e84730d7c1b080010d0601041118015001e017488d84910cce08e4843930f80464c2631f891884733f8c7ef823925ae40cc13493fea5af199c24891d88473080c103832b0c5608e41e152018d6a08e214fc46927d2032a067c001052e1a0c822829f225e4c3c3a8800f00ba0164110911b019e48044418881110e475c91891e925ae1c3c2099309071a4372984c34700820df41ba838305fa107410482eb210e08ec011937303f14b5e9a78000819f11fc24280cf0d4d0a7e0008683208a0a7c90092b388fe12449c8911aa40301040b390332402421c0119430a403098401982070cbe440489bc02500cd0a7e00082970d06411402088812462088c02e911b09224c5a000c001053e041c819906992aa257e1bc86f481cf18fc3318723287e009a000d137053e000489780e7210e18fc34bc6630d2906060c0816685270a541494167803e010496b40e7a0d20de44aa829f226e000489786630d2e059c830913701ce426c022829f020e40cc0e3904500a641a44408001225e48c43318721225211ac4af911a81cf41a4440923102ce418414f8001225e44dc02c92010e4244a4073895f208a49d488d5201a0d20de44aa829f226e0004900912e81cf059c8308059000244bc89b87230e4243348948295021e039a834c29f020e40cc37ac0ff00d5059e14f81072066007c0218067053e44dc000912f0cc60de44aa816722521c8434b4167910248c438886f5210e010c14f9137000244bc331804f2236059c4afd0692202129c4af506986f2255489b8001225e198c911495f910e472c32f803b08c2150c14f90690b15251601d846092472204918804e923b007c33181030e42246694c80648deb0004897863f00860a7c0839033003e1bd214fc001094a44ba0b3c001225e44dc02e8057213624ac8224107800244bc252891d22362464021804520c2426c9d9891d22362464022909b0d120104822804320c200fc000912f02ce421c31f8107226e198c7f18fdf21ba248c86687232346088c349840f06d20a7c4a789550786475c1bc91ff005601ac11d904d01d600c49844923923201048228045213600fc14a932c923300048978167210e18fc08386f5a26e198c0c080668c3f1314224418186f24c920b3c919209a059c82280412776059c8229137000244bc331888106f2248c4af8955219a1c8c349861f0de9059e0198107123a446c000912f00ea015c00d811d128a49f40e0943500ce2204388857f2566158c0c0816720c150d6021804520c2426c0c091b2928b44dc000912f01d6042c866892180d60de44aa9202923300cc083891d223644dc000912f0cc65134822807500ae006c093906100862514032837912aa246408691290e424da434991010c76248489d49198066247488d944d208a015c03a801b024e41840218107128a0194440857f0e220474000912f24fa038c95981c104f6158c9b5816d1232426a959c05701c611f413d868928692516019805700ea006c0948fe31fbe03ac93e80e3082a04148668945256551360198107289e5134866544f808244dc000912f0cc61c8c14080f700ca22141bc88df12aa0b3c9b486930476440431d92b7067244eaa26c041020e248ca18c0f500c9248e019837912aa248a495c28926d5041e48e911b0046009484391010cbe4a9c894892b020e50c41309470a86344dc000912f22521c843b689eca7ff09641e1492b923a446c01291010046421c32f92a7125644a2953c4a7270524ae000912f003a008c8438025220200848268921227618ec07591370cc61c8434993ff12a1248632f85570672118c056820a923b44dc000912f0cc61194023891d01d611ac9398921003a00944aa9101286244a439084b7125524760239137000244bc331891d003a00d401980312202421c826863d254e011c9758001225e44dc38f913f0e46433438a863d117a24cc8ff90dd04764fcaa1ad36b2135248e89b8001225e198c13082070c6e1a5248ed137008e0004897866308d62474894804712462484445895500ce50c6000912f0046009401090872202413432f84ed08c6) (ReplayFast.packedGroup 6 0x234c4c3899904921fe4409879d19890246822904d027e4374005909b0242010401080eb00c2220438882172666433444191d70056421c0d79101022a023e32f803b004201040758061110e47a44418897111a044481981a900de023c048823b098a11a4231837f099106be8268021208a010409080eb00c20de44aa922282cb22042bf871111060d3408f821122ea0592090d04501ea41340d78121083a04fc86e8021208a0104030888723d2135c843838506160c5c89d865d040911a601d8469256d135e44391e906260e12264c543028111a61858384835f0484826813f21ba0084822804104760f74264912908d2433407a80611106475c0fb81af210d132611d8121083a4134005909b0042411402080f900c2221446f84c9219a09f416644c9a09a008409f90dd0476411402080f900c2220c8eb81f7210e04841ee81af84c248aa090d04d027e4374005909b0042411402085330c3a4dbc89480f900c2220c440837923ae1c444aa9333042a085c866827b05060a1c1a4812105de08ec06581f7210d048600087150ea244bc2518698819741340109045008203e40308887239622049c38883111a3f747f0823b04c240cc0378093011e21b426284d50992135c0d78121026a440447f91dd0b3611fc06585ef0bd616229b7c5330c3a4134005909b00424dbc23490cd271e4fb48a941f7862607da9c7d04d26de14cc31b800108fe129489793458cee1a9a299d04d0042411402085330016426c9a2912f0cd2413409f90dd00424114020888106f21c444aa938f20c24e4483c911aa7230004340805b27321a529a2d345225211a4866904d26de04fc86e8021208a4e44440871105e209ec9b95391808214ca9b9c00b213641140209373042911a6826813f21ba002c84d8021208a010407b827d08d2018489788810e224ccc9b9c2110cea0d3488d9061095624e29b7c0010eae1d3c8668469225d4d16826813f21ba002c84d8021208a010400080f900c2220444283790e22237c4aa93450e2a4dbc8668751225e19a42518692a6df1c54005909b208a00044b5827d225e0b443a68423227d4d16250800b213641340109045008203e4030888111064d1489780010cee48c48d2921522364bec880934f8ca24dba9a2d04d0042002c84d9045008203e4030837912aa19a42518694827f4134010800b21364114020813f225e19a423490cd094a1404441888106f2469438889550f8a4dac880827b268a44a492186930e2a1cd489f842f05e2413409f912f08d243349a291290016426c252850106f225543348021110646943e2910124861a4c39a913f085e1c549a2800b21364114020904d027e44bc252850111021c449b5827b1106475c23490cd00420454a0e82eaa68b4134010813f225e11a4866800b213612942808883208a0104440871126d609ec305888d00021d5c9a282f1022240cc03781a9011e08ec1755345804204fc8978469219a002c84d84a50a02220c822804111021c449b5860b110e472c44288b3083a10bc89f86090b1e07cc0f8813522e94ace34a92438c6e18fc31d9087227600ec21d49458cbe2512234c00b21360084822804101ee4cbc4b542a586f2018209fc021208a010409f806100ce03dca34413f827e421c010904500820a9486680f70542518a152d46700021d44440923111064694005909b054a485488d42a5804211a431b8651054911a600086770d4e1f64254913b260a440209fc0010cee008482280410ca604fc86694230fb61f6489f913b0a9a03d40318883110e46948e593050b1e44043029243225104fe822800b213603dc3298021008201844418881234a1c44999861d0cea446c09f811f20c2016c8e8847f09520a9697d9100827f225c0109045008221b4037903300660824185832f027e153489d42a18c920c640308239916e07ea067c0370c45002e005912f0472411406790cd01ee01041509061269e440415290dd2566421c8e7847f095201ac88d88810ace48c423452b38ca203dc020802325660c4c0308315209a220489d8557007248c4230847f09524d1488d42a58ca203dc000868300821a9c3ed84a9095a44fc88d91290e760a929a7d045019e433407b8041004a4d3c89d80611106469424d9304a69f0a84005912f0fb20652989c0250a86126c22542a180021a0c02c82a104491dde3bb8308a567008c07b804100c2220c8eb88992276221c8f487d5227e48ee211838497eb010423f84a908d6446a150c0cf219a002c89791b521ba016482280f700823f8c7ef834705424acc8438bf5003a48ea959c041004648ee030888723d20e02150c36906da08e400086831fc63f7c91d83c305424c4a91dc171068e033c866800b225e411407b8041256644040128061110e47a48da923aa5670ea4185800b225e46d486e80591fc63f7c32893fd210e0c54189913b209a00e42ab934700364e34231400ba08a033c86680f700021a0c959806b1102221c8f4934f0446089413d8347001641848f5923ba47643729a3c031268d002e0e1800aa69f4acc06790cd208a03dc03588812462010402e931722354b7631b865f0cba4e9488052d7865a1f8a959c0010d064aca832c0370cba0ce410446ef806a11722b9c0f724e50d862b9847c86bf18fc01343218cbe00ec231426980f2484211cc715208a))) (q (ReplayFast.packedGroup 6 0x446c092912f092206040008121213607cc2488045065a41341a4c02112f907ce005805722360494897800f041218dc0f6c65f2202009483c41818002002c090909b20c24d5486e41258002002c090909b00ae446c0299061001e194c104830b024a43744a0834d24410496007865307260822090c0551225023e334869480170604822804102424404012860b00ca0de44aa800b011e4f8c897408fa08a01040c08121220200943058065011e220c8d281248017023c0c090450082048488080250c16019444191a50016426c334912f024b00943ec8468811f002c047834703da0dda047c08f032a049c0ac90dd03024114020812122020094305806511064694005909b260a44ec29983a326260e0c0f6834b069204943058181208a01040909101004a019444288b311064694982913b0a66023c093931307460e0c005909b06f2255426b912f110e472c44087110cea083c88d937300b644a430381ef0b1a07042b18188824b002c84d8121220206048228041004a182c032837912aa135c8978883234a4c1489d85330896151444288b311021c4404781331fba3f8410a8283024a182437b412583de07cc063841f0249135e334922283db023c0c090450082048488080250c16019444191a5260a44ec29993130746049c0f688810e22002c84d8001250608449b19075223609ec866912f00b61d4417884c923a60452264c0312622055a1c1c08f034e15540ab41eda1ba0604822804102424404012860b00ca22144598001083a0e0c1f88409081a07b40d381f30c0e1824894913f0ea61c3a0f6c181208a01040909101004a182c0328883234a07b4234d305227507b620e808f09ae0e8c0c090450082048488080250c16019444191a50a66112c22485c5011e4c4c44288b323ae3f747f081f903f60f3c186846903da07cc2f581c320c2049c0ab80310a8a40cc266823d11f911a611d83a3024244040128181208a01043058065110646942998449098a023c9898555011a055c4b79032874714cc0c090450082048488080250c16019444191d70992023a1c1c41d030241140208121220200943058065110a22cc44191d7234a023c1d184690706049c2ff81f3034e4c1489d8533262615540ab84c9861613222aac121220200940c090450082182c0328883234a11248eb808f006e00c48439033011a07e21d1d0dd0746002c84d90450aaa41841bb81cf069a070c59545558302411402081212202009430580651106475c8d2808f024e4c1489d853320ca1124989908703f207ec1858157006240cc0468a9a874700041ef843508621d5416d884b0e1d0e0e047860b08d2049c0ac90dd083a06048228041024244040128065110e47a444288b3110646940009305227614cc2258449070613141d181a707be07cc21a84310c0e1d5429791288a670484880808f0c96135e83290868747002c84d83490696048488085450a8606048228041004a182c032888723d2220c8eb808f02663f747f083850616055c01b8031210e40cc0fc823d048a01bc092c3a3024a21b2264c1fb0672421a234d0dd0016426c822906106ee073c1a681c3138d0606090946482cb18fc01186690082220c44091d70e2247fc0fd896b26d6085c17b83cf05060a1c09fc219119a093a090c121206641140b2912f0a2a44a407c84a1027d059682284a501ea04fe035800b21364114020888106f21c444aa8181225e19a4252813f042e490c0b290dc8303221c8e5888124620484819808f0072002c84d80010cee194428a91290942485488d84a908c2150c8ea8474827f0de44aa800b213619a425286948243023c01c800b21364114090912f0cd204fc9d8913b0c7612940c0413f8016426c090912f0cd2411423f816711021c44020821706f225540b2813f21b906be318937a82cb002c84d8669011e00e41a690610d2a049c31b863f0c76421c89d83390aae082c190914502ad04fe005909b208a0484897866902ce0de44aa92b282434114076801f0016426c090911b0cea123c93941218ca2023c0008677007212a42308553024216a48e8847500b615ea090c08f0ca200e425484610aaa514c0008677010213f4065c74f0d4d023e005909b208a01048268021027e437409080eb00c2220c0b291a520c2023c30e86750cd2446c897805b27160246010849b25f5023e82280410016426c8268021027e437409080eb00c2221c8e588810e22220c44b91a52666085410b90cd05060a1c1a4808f225e024488081af2252125ca1d92fb2752421c31b84d5019640cc18bc033040d06be0108111206606a418b81af22750c5e2a78317028106be24d87d5227e182495d40918016426c8268021208a010409080eb00c222043889333219a023c897865100021d4433b8021008203ac030888124622fd4353408f8016426c09f90dd208a01048268021024203ac03088810e22085c1a48215050e0a0c99990cd110e47a444191d70056421c0d791010076197c047912901220e1418580cb04150246822904d027e4374005909b0242010401080eb00c2220438882172666433444191d70056421c0d79101011e44a4251865f00760d2410a8287050609ec1bc895500021bb47ee8fe31fbe3f8434c86950e6a18ec89f80cb2276082c8f6832701220204a0383c3083e207444a821910e2) (q (ReplayFast.packedGroup 6 0x1b2e36986cb0c69505e2039416a6070e54981504d90c24132492c3d30f121fea2c9c9650e82164c4928966a89b0f749b99204a86b1bc4824532b85c64caa9cec3eb273950c629085d10c25508e0529422a84b1bc440b54238132006aa0ec521015a1b7c92854078b5213f29ffc4fd27fb13e4230c65708c14fde8a887faa7eb10a48b687fca7e30fac42a85d310114a369468814a723217c9c853ed82a615729ebc5d527ad4fa62fa88450c294f5e4529143006202740a1801aa25f0f4c89787faa73b174c9ce53bd8cb6117a9dcc05505614e3e1f4938ea76317d430953a58a7604c29cec85923a94e462958618a71f175439a538b872a10c29b7c0a9036e4dbc13a537b881a212c1ee839508694dce8c785e104ce469a9b7c26f02924d5632c8208a6271ae43fe530782960cfa7f0c3dd05aa3f82970c0a9231d4b7605481b6a5b70b8c96bc86124094aee30c92b38a5630e2930c5d312dd49469e084fca487054c19f522b80aa006a910c6f112c9166e316859aa40b0e5421c51ed8a5a18628f2c50d2091475636b91a6a2eb0cb401b820892cb259440b4925924a137a8abc67f27e144fe2fb91629fc71fac3d582f71fc523f620a88fca2771a1423a512fa31a0c6a894c34322370edc13851018a6e156286ec3b104e1433604081b0a13710344288436a10f218c826507582aa450a830c6c3164141361c88438a08b1e744044893811a224a819c79b10113f8e94888189fc3102421b4fdd8baa4f4a5fac7ab1029271e43188c692fb0bdc10c496f8be618524a0c219045233da449c43f1236224c26e491b879e17140468913827206c247ec0d92615231e2e78614912b25a49a24893924e228a40ec90113211d5626185b88e6b02a40de46f784de08c437046238aba1564305c0392671166e31986e0840700dc1014589880a072440a81590f520dd22aacb45011a2a1a2a7c653040915162ea91988a6732bc6e7808d1619135e2ea81bc8993016c23b4469880e0e2c21a442b808a123c33a806724a211b220fc64b004d0e8e44c831508550e0e02080f700c10d2e49988b700d50d260178899232e4c120dac03102ae067c0da85b8866b014c8ab43278cea0852146c02702024982122c1290611089e1bc895527b506ce029891b0311002e31f8023110622048eb871123fe07ec9b583cf0452002a0c0c023020249841af4125844e0a9c0c380e8801719a4022936b051a085a000c00b018600043768fdd1fc2048484d8045024a421c0118181064e015c19a8065110622048eb871103660d24866932d20660d2c89786690c7e47fc9b5821703f6091411e828d85ee0fec14688d911290d2e000800b064e06cc02b8349219a4cb481981810242426c0228125210e008c19a80651106469409d84ab09524c1c894434983020004005812121360114092908700460cd4032888323ae0c9c09d83492066009c1af864b225e12a4880434983660604000800b0242426c0228125210e008c19a8065110e472c19380570d0211f42b1807501c604349dc9128855319a431f87390d2506ce0c080010016048484d8045024a421c011833500ca2204388888323ae4694193813b00ae3f8c7ef827b053a0aa4151936b042a4334897861d004e12a40fc81fb2066440411d830b00ea0244224844b209a13142a18031017e02ec0d988bf09910cd6000800b064e04ec0c08125210e008c090909b008a03ac19a912904ca129c8979101039a41341a4827b053a4dac86688c3020246948eb903300624b6a1a4c00b064e03ac02b80e300ea03fc81943358016015c000810302124fd4819433381d649ca193d11b0002002c0c08125210e008c090909b008a0c9c199888100cd0cce000800b0242426c33a8181008a1c449188215009e09ec830810501fe014c866932d20650c9e33a942484b317d441141818016000423f813b091e446a09dc057201504960008125027611fc805911b0922122c89791290cee194c065413b83024134832913b0002002c090909b008a04ec88d812520160964897863b0cd200dc34a894f234a4cfc880865f25ae082212cc4a9220207ce01288c726090606092813b22360004340800b08fa158c090909b008a00840c0910100ce152c90241cd80424eec92f87c48303049409d911b00021a04005847d0ac6402c090909b008a129c89493bb277a221a09dc1cd072607340c0904d004204ec8978653024a00040058121213601141048011007644043ec913b1126072a0f6c11b13c907360c081968397153c9eb4181827644bc32980010cee049400581212136011401b8623041206041928333024e072c44081f300cd072e09380010016048484d8675008a3f8c7ef871124624a0c10a846d068e09ec2b18189039607341e186b525c104ee09d8259209a00dc832832d2276082431d81ec84b300040058121213601141a4413b8002002c090909b0cea04940228fe31fbe06041a5904d0042019c8a9888311020de413d91a5112e1c44918895525ba4a0c23683470ac64f6c89d83a30c7a440401d8209040e0c2c1938335027600641c181cb031104ee010800b1fc63f7c07491e7039604741e1813b04b206a481943a383020d2c826802120f10e0e008807b23ca08221a5c12500164194093913b0c7641e40f9c025003e4404819807523cd0496005805300ae) (ReplayFast.packedGroup 6 0x123c1d58243077a09d47ce81f5075616941dc85b309363db401c83431d2a157418c854d18e13ab63228027117a0de445c888f0202090c00e8ead0126001c030550d891e12847c64ead8c8a00741d583bd04ea1364a8780391d5a11fc25684a9051a011c7c64ead89b2191401388bd06f2090c75686f50706123ca80ce6902763e32756c4c524120eac2d683b30e9e1f543ec87a30f96486c21988232a023ab47b487311982323c4178cc29d5b54341898eacaa1f136c12183ab076653dc3a787d50fb210cc7c48f4f2a1b1cc42118c8eaa0331cc35e8c74a8730404121889d07560ef413a85b70b4a50e44ec95010faa3bdc3988bc50e9e13f403484d91775540633b85b7075616944068ef1178e1fdc77b874d178a1ccc35e8069177613fc28e86510d4d50e6121889d29e20eac1de82750b6e068c2d281a523ce00dc329854f09fe50e4a8094e5101a2eec5e394f70d7a1d3c5e25501848654147a7543984860eac1d983b906fa0cfc5dd87d509b610cc7c48423176d46ae0d281a111eb0a9c07448e189b646aa44ec3bd076623d415682b104f653c400e889d29de50e432281f91172237c47082cf0e5e1c743998fc51c8a3ebc1328f99008e123c14648e1877a0ecca7682b0913b0ef41d988f5055a0ac4a7883ab04ea16dc0d185a5034a06848f384ff113a03ac070489d806e06940d191e704f6007444e95010e3a543ca868243059e0a94470550d9c621214a86550f8e3a06940d191e700ca220c44291a511be543aa80ce451efa090ca82489d834a068c8f380072a0201ac4418885234a223446f95111c8a22747be55118e3a543e16782432a0738c470c864301215406023847f2a1a540ca808f98aa1b11fca808e34aa071c7412182cf11ba256c4b08f6d2a031a241a25439803a16dc2d685a50b6653bc7108eed02021c74a8682cf11c20de437a806108fe011ca8748f591ea50e41d583bd04ea53c4a8194ef2a01543e1a2937caa1b1984344867d1dba3b94023863909222462a85d39500c954060d281a117660a040748e54a87354041d583bd04ea53c447a950329de1c7490b88b912ba237ca838961034a0684a1c80e91cc150e608094ef29e200e40d281a101d20eac1de8275033e394c0899438aa1353f4089550187560ef413a94f111ea540ca7783ab077a09d40d281a12a022ecaa83c28101e20b3aa81d4ef1c8a16dc0cf85a5151a540c752803909fe54147be550383523912a75c0e91ced23d6a7883ab077a09d42db81a3033e16940d291e7006e13fc47a8f7d1c8a3a9426d824303522aba47ac5a50b6e06940d191e709fe53c41d583bd04ea1aac38e95031c62190c47a8e250446198433e94eb1c79540e12195032a0b136c64e550384861c7408095031e02088c344867d1eda3dd402384910c7224745dc8bc513b214a47b8550384fe2eca47ac27f0cde011447a8214aa030a040748e16a9df5404a778e40aa0308fc1218ee8a9ff53fc140827d1e2d53fe2db85ad0b4a16cc72b827f1ced53f60d281a101d153ee0d281a101d2464413d80eb02d153e69328064a9ef53dc26c84d31c6153de71c84db1ee153d63ea8822a66308549988e70a87f50fc8ff54f3a3ae253c34854f18346069400d54ef84823882a76c0eb232153ae0d281a323ce38c400e849d0d2653a64aa837929cf06940d0806b070603ac0708e16926f159449b932894f707ac53d54e5865e0812a71c6570caa1562a70c85307da1784a6591a70f221e92a6fd18f0062529aa6ec5370ab5530e19c94c2a9b708cc15847a58da21b2431a47978f2e1e9431a4187882217ec0c381d2a9b312e4258867b08f9535e2088177039d53562fd817903a1534e2fd817903a506162088185039d094e2d785a90af50936129839b049926b64d681dd139129ee0f381e114f5534629884faa6b71d2c9ad54cf8bb621543cd94caa99b1abc26154cb87da2022a64c82b12c9517e2f0945ea94f1784a5354bf82960d028c6c3c9057252fa18fd18d063d531e32a86e30c661e9aa62c5e107da214c8d354c38cba082aa57c5e1295d530620b82b38f7217e441142af85660ec415752a3829a4a8aa40c3e5290152fe114824ea97b06c40408114a967213438194b2a977030c0e454b9829a156aa5bc17d032952d62fa88492967105c41254b18baa45aaa57c14b294d52b6055918ea957215430c54a98ba617d44228616a94f0fb48a154a587da463c278920ca94702ac0dc547b8ba651eaa50c1890329260611482bb1301527e21c949d88120bb2a4dc3952933215c21a549788120f7ca4ac39510c610d2a49c39528cd52461f091a6903317c420287ab1031523e2ea8851290952361ed9472843f015410f548b857a08a4360808d049d52263789487880a17c440b54858bea1852a41c40905b610c2a40c14b036d51fe2848964a8fb1964103546588125192453c3d512361e24453899328c151ee42e91a6a8f3172c3fe5477845204fa3bcc7790a81453615e92208ef71dec122481982c620648a681c8a8eb0864466824aa8e70e4421a54718cb20812a35c311036151a62e7896ea8cf0f7c21a519b8156466aa32c2db2291518e11482bd049d518636185cb0ffd517e1f691a6a8bb17d44248614927b172c49e545987da06eaa2bc7d10af944be3c4912ea8a72154822544f8caa4d6a956c21b2559))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5219cc33902ad23b647688831fed23b68d288ed0d323fee4aa83791fef009437a94e69b731bd472248ed8cd2199433186610c7a1c5439b8025267e112426288ed1fce3fd493d8ff691db19544768feb273e3fea476c6550ee61f247f88f230d5a49aa392c0091c521c9479b937f1e4e007c25286f511060de48d291d712aa36e4795863d260a488c9338f430cc2198c7a386550ee623b479f4db9834606946dc801aa6ff53c43928f371c5216b42d9937f1df64d647a394dd0af6539423f848d24323cbaa72d29920d2499aa6ec1a30b5a16cc0d0836303124ecc2bb54399e563ccc57cc65715f14dfe2528669253238a48348694a6634d642bd847ca53318f431f8f2b00763b4a933c6650d2936e601d80391da600ac7444227844e019257cc4eb08bd1c960d181a50e4a006a44ec04700cd1c960048e29077a0ecc00e889d1e56126c3928db90cee19f433d86791df60ab47978f47008a2be4929d25324dd36e6795849b0eb6193435384ab1e5e011c3c58ca381fe018a3c5c49b110622048d29231267e49bc7a187cb1e8d1dbe3d894f50efd1c9644e8f2b09360074004864d1c523ccc91784d519461c943a386ad0c6a1b843b787f50f223d0c323878a8e4b36e4795864d077216cc79f86a50e4a1f543e78f430efe3d1c32393050ee218d4335890d0d52251a392cf330b5a16947a686110c0a1c946f14db99e6619342d685a50d4e1d647a686110c0a36e2651c89d0cf6499c79784b1194536f64088dbca4cf0ef41d981a5034219dc33e82ad01d13ab633e86a6994b1d6c353489d801238a41de83ab007609bc44e4ca39e66122c7148103022e292a57cc1a5034203ac07680df1cb5227657c889c993315942154af98c9a11fc22784ad09523ccc797945126fe3cfa44ec0390b4a16cc44e875b09d648244afc6e70f36157244ecf330a2f128460b4009a9e2002479d8e29113a3cac4af847f091e129428b495f80763b4c4af9216913b00247148f3b29e200742db819f0b4a16cc21e864309b613fc44e82471da600dc744855b093602442a5891715fe36dc445808700c6011c02280431e5e3bec75a91b308de05fc11245178a2e3cda470c65d29c922762d285b7087a13fc0048e291e760eac1de82752a09145e8e88f2e804f27ec55680891929002601383ab077a09d4a7885171ef2390400e889d1dd200dc75080091f8212744708af911ea3f5257cd4fd054e3ab478948f58e46198c8e648e1804e0eac1de827529e2145c7bc801d1c822274774803700123f0424e8ea11ce20e0e02081cc80133de4004847f090a47447ca40099ef2227477486531d420e0c4418881110e469444b871123d2072c7ec800911c23e5447a8f130cfa0814a72822506163d7c48cc347070123d60d281a10cea252c99848e19d423de40cf85a50b66156c9d4854b09aa3eac2558c99011a2be2004c653001208141859266913b040420f88bd06f223847e0889d1f2a011c242806491c3107c45e8379020212740b3806501ce39c40228fd529fa0a9c789489d883e22f48ed83792736059c98f8e7104ca3eaa28bce41003a00ec01c94ef1dd23a8428b83828f8b010c03043838dea0e0c24784a1094a39c47ca8fab04ca3f0228bce411106475c0fc835f03ee19247e08f5f0fb23f62152c06f01e2024a013c89d29e2007401382a51c6a1a0428b8e3d0e5e18e43e288e123ae11e44a7847f0d311f1600e81a3034a479c01b8e311c3212743e289171116539a28bc89d004e0a9471a868129e200742db81a30b4a06948e984fd1c721ccc08488f523ce00dc71894f71c32190c24b8449122223ec28b847d29ba18142a58e510e9a375a47ac0271c72042439994f1003a53bc710864511c222e445e88df06f20b3c13d94fd0706385a152c027113a53c41528e17091e007407b804700ca220c8d291d711ea388432288e091eb068c0d291e7006e540a470d4ef03f2388246ec67529f50a96a768047003a53f413d82a71c4a19d49978214804f2274a78801d07560ef413a8101004e23d446e8047054a238473694fd04f60a9c7868675042a53ec461848523ae3dd490b803b1dc92386023872f0c7212443338918854b011c080801d194623847ba803b1dca485c15288bc91c3040424288e099471cbc31c84910cce4a640b348dd803a328c08082431f221cbc652888311ba0b3c13d94fd07063992652c6390b6e068c2d685a50b6606948d291d7242e4df48f38f6d09b612742244ca38202090c2db819f0b4a06940d0868108f211fc25384ff287232940749191054e149ca8084db155e2cfc0ee8ca2aa033dd47568f00994b090c7308e6d09b61cbc4fe8529194950e608088e11eea1cbc024816691eb009c080824329e2007447a84d929ee3e9c01d872f00d20d7c45c88bd11be0de4167827b29fa0e0c73448f58b6e169427e810104860eac1de827511e93ab6022866929f531c623f84a302763e424afc95f117923d608d89fc804f040444e94f1003a50e43228027117a0de447a8c71008e0182638c645004e22f41bc88b9111e0404121801d18e211fc03080070082024c26c950098e3191401388bd06f222e4447810104860a340b3800701261364a7b8e691f1a12a409d48f5a872191401388bd06f22274a78801d034a06848e98c71051a059c02380451cca23d47824c719d5a) (ReplayFast.packedGroup 6 0x68c0d28689003600e401b8f751dca107c45e837913e639b42aa8ead88fe01aa4f9d39902cd25d6465800705a21c9471e8101024a3f141de81a307560ecc0d289750aaa0ac473682811d5a479c1378ee5047e044c4f94ead800e0b44465812512ea155471e8e6d1f8a3dd475691c11e193ab6020849b038d2f2e08989da92eb3a742d285b3094e156c3928e3d08fe129c7ba854b020201ac44391cb08fe3f14392897529fa39b41408bd492eb0ef41d982ad0d12413a465c00705a21c9471e8101003e04947e281a3034a3e44023897504f62f2c8f3801b1dca00e411f8e9d1196123c9dd9253110a3f3446f87c9059e1c9c7e84bcb9f8a3e443368101003e3dd4242927292eb001c16881251f8a1c9471e81a50342123c07880e91cd9232e74e8ee5008e040400f82a11f910b463928ead077a04941d982b105a219f4a7f8bd285a3232c3928ead12ea0ef409283b3056206940d183ab05a209bc8f388f100121d6c326819f0b4a16cc766822329fe006c0fe80370ab63f9c0228a8f179601945ea888102721c4475292b11ca53f9e7128f171e0a03c472b4ecd89561a9a465c1a503460eac1de82d104de479c004875b0c9a11fc46594ee9d5b0eac1de82d104de00243ad812507663ab423f91cf1d770ab4a7e4ead84ca06940d183ab077a0b4413791e711e2049439283b3020a53f41568ead1d76011c7b68f9d267e245c445806a9d774e8444092311d9a3df47b6866d2652013c7c288891d753b369d088812462220c8d2933f1f3a4cfc9948fe71fea19b4444804f1d993ab63ec895fa0ca065a478c01f004a38c2168c725020a049400482d112be1d6c32683bd076623c475682ac91e30494392950929fa23c24afc51d29e6257a849d09322be27e415e8a42a2bf0ae41608a02a12727cc8498a1692bf1c944ba83bd07660ac4478c9db11e253fa168c0090eb60eac2d286e705a220243ed895ea1270b1c505495f85a2457c00482d1034a068c00d801d12be1c94a7b847f2126388476c8ef12a031bd492f933ea1270414255950300d6220c8eb88991f02107c72442d1834a068c004875b00360074373895f024a1c941de83b303422004a7b847f09565404a7e827b055a424c3ec950305a2038299bce211dda3b74080866d24e50b4623f80eb0a4e01ac442933711be38847768ef70e4e0b4299bc88511be54147228e510e4e4cdaa82c88511be220c8eb823f083e0b3c7be87271f11540e7168f531e9e3b5c023864b0519540608985ad00121d6c37388010b4a185429754f780121d6c32686e50c5e1a9a4afc75b0c9a16942d984eb095a182c4af845aa9eb0ac411154f38a3a46428afc3ab0772153ca788037067d424e1d583b90cfa153ca7882250f3a00dc1c4833e963f457c10a412580121ab43a5812521262c7aa77c48f09363db2a74c023003e3882849c64d0dc619dc1d585ad07661694384884110121f2c4114b1f8012049407380070e4a38f47ba801f02022c7c772841f0c9622f41bc9093051a059c0228e6d23563c32849c47f090a402c7c84b1f8e96196458f94e90cc21a0434190931e1a019444094fb0f8553a6356874b0cb24d6ca7494ef008246ac73654ef8cb24d6c26280e71eea019444191a50892191c7e494c327523a72a61c037298553a6a748c168f871c444a58e6c824b00240038725077a0eac13781251c7a1ab43a58659163e06940d191e70202007ca7787c3096a305a3e1c67f08fa18d43e18708a9df06940d191e71eea19643a586ad0b5a0ecc2d283b90b663f349298f910d02402c00d86350e1200dc3bf88230ab63a74400854b0dc214744f45253808e494a9bac6770e11049633b80090d5a1d2c2d683b326ea04942d9867707560ef413780090cb21ab41dc87d50efe18d2a74c3bd076606940d0851d0e1a0384155537580121ab43a583ab077a09bc32c91c78cee4dd258fc1a50346479c23f900b08fe2c7c24293451f212c7e23f93451ee9223e24e84a31ee1001e252800686bf16dc2d685a50b664df47cc87230cc618fca79835e8aab0ef41d981a5034203a48e3834485a3067c0d082cf05a2223c11d808d0aaa078c58f54e79c62039e32b80e6a9cb12cc60b54dd84f653f29cfcf6d1c2e3b629bfc66724e54c3ea8593689ff704240808e389fd7388471a8e17808e4c3a4bac0f70202385a476c11b2321223e0cf81a116022e340ee8de28c4301443d640f180de03c4025412590461c22049c44f0035001e47687250012001c71890690d32480c38a87371efa3e2435686f5110248c44ba80931eda1a0423e927b0e12158c7c2880f0cca18849334093a4de25e47c287c91f01001e3928009077a068c1d581a523ce09bc0038e21004653a40d281a323ce388431f869924064af439c8e451c6a38e4253900a800f195c092835f0126475c003894f0e6e1a62092c1a50346479c32b86f506f2255434c92030e723bb403480e789d64d6a049c63f06be477c93340078202007c11f835f0302039c45c88bd23ae001c0238045111e0de44a780930d32131438a86e5024a1ab47cc4f1f80d61bd40848e3891db1c9447680089cf739ec341867f1e3d39ee7f586871e2d049609286810d0a3faa6dcc04708d904962d685b3034a11f46dc8f1f0af63fac726812502ce39ea6dccffb24f636e27fdc6f51ca123b631e88ed1ff6)) (q (ReplayFast.packedGroup 6 0x19344ba86e2888f06940d1874723ce111a299c125001a54320fbc67524e5020e041809383460694a7491e711e1020e00680931c6a122c39281251ff6020c2628009000e0a9432683ab0b4a49cc330866d0ce2391472686ad0e8e49ec90986e081271c940038125001a0a9404184d5012607dc7b6848b001214cc3a394511ef914ce092800d0962370a0fbc4c50012193439287150e521cec7be8f890d5a19dc38488410dc1024e00f8725024a3fec04184c5000e00341528009077a068c1d5819f034a479c1379381012614cc39485051dda3e6402381f6812706940d191e70b6e16b42d285b30c8e024c9be4647834a068c8f3848b0c8e08fc63846478d4a325a049c23f1779020e092800d2a1a1c940928ffb000e003415280831c6a011c0d181a5012638848f388f11c6204d60328883234a04d2049c0470012193439283bd075607d4011826f00ca2204442923111f607b472286ad0e8e1b8c4ba92151c49020e09280830c8e0eac1de81f504de068c0d28bbb1772024c91746478e4a0494003800d054a00242db83bd075616b42d285b30c8e09bc9be8c71808e007c7fd864d28a2019477688810d5a1d1c9188c708c8f049400685b7034616940d291e709f206940d191e709623052289c5b7077a16b41d985a50b6606940d082ad29d5111e25891ce83db1ca42894083888e220491888830e4a08fc11d801f024a3fec0048007001a0a9432681ed010651443238eed0d5a1d1c638c6e312ea48547684975875616941dc85b31d9a49aa323d451234a08ec00f85b7034616940d291e709f24e047be813582d61122041d1a5047e08ec2db81a3033e16940d28edd23ce13e47b684490c8e3e74a618e951532020c09a41ed8e4a04947fd800d0b6e068c2d281a5008e3b748f384f903d9111e39281251e3d0b467768f63019e3a92152c5b70346067c2d281a51c7a3e9c7c8801f1ff6122c02382d1054a08fc77291e709f212cc7ba8af50106006c01b8e9d026a220c0324135a34a21b409a8446854b38f47d38f911ff60b44023848b003e16dc0d1819f0b4a06941528ee523ce13e42598f7515ea325400d803703fa3a7468d813900c6497c22342a585a2011c245801f034a0684a288065051a3f14441861d111a0a9473694fb01d20a9c78642d1808e122c00f81a3034a13547ba91e71dca07de146816b8c3a49ca006c125000e1c940d181a505a2006c00e89751c7a3e9c7fd800d1f8a1ca463891e700723b9474e823f09423c7c441888523ae237c0fb82cf1eb609ec8bd834706c60d947628fcd0ad205aa638c725000e04944ba8f75034a068c00d801d1c7a3e9c4f98ee5006e3a7426a849718e23c7a006c725024a001c4ba8ffb1f4e38f40d281a305a2006c00e85b7033e169400684f91eea13544f98ee5006e3a740908117035226c26f1c791101127ce24b89f2801b0024356800712ea38f40d281a305a2006c34481250e4a0ef41d585a50cae479c935826f1dca08fc00686e50dd21d2490983b90b663da2006c0391d3a3fec71e801d033e131422784570276045c7368a011352010403782a5026a00324bac2d1024a00246f189749ed31e443bf4de38c9a1ab493587470d1216dc2d283b90b66468c9a787b509f21dfc3c886e092eb0b4409285ad0b6647844ba93b326b215eca6c91f092eb4e6c4ba4dab893612847b84975a3a21a9439281251ff616dc2d291e109f20eac2d683b312ea10cc3088dab1f663d5c7b18f4f1ed2135439486051bc53ece035819f110a237c7f88faf1f7a1c9c2118fb29fe33fd4394873b1fe13fd644288df033e3ecc2118f8909aa30b27d9caef1b1202341694dab8b4a16b43088e391c8a38b47288729084618146d54975a3c206940d1801b003a1c944ba8e311fee220c8d293050faa39224bad1e1034a068c00d801d024a1c944ba8f711fee220c8d293050faa3eca4bac725024a16dc2d291e109f206940d182d1003600740048ff51e9e3c7c44191d7238200dc8d18975236547061de83ab04de3b64373889910023e027fac4d5003a1c9461687291fee220c8d2931f27523bb401b8ea492eb05fc0c948cb8c9a0ee42d986ad0c6a1f643e9877e85a31c940928ffb05a219ec004864d0b6e16944ba8e25008a3fd446584f911e238c403288831102469438892551c8a1ab43a386e1260a18d43c88e48a09f019493292549feb25d409284a11c7125d6168939b12e93f46022932f24a925d639281251ff60b4433d80090c9a16dc1d585a5077216cc46584f912ea1ab43a386e10c6a3b363c8877f0f9e20224bac01f034606944ba801b006e3b340228065110622048d2871124aa3ebc7be945b1d493b364ba81a50346006c01b8f091e023a1426a806b18e3220c8d293a892eb007c4ba8f091e023b444f9c41f232e4c7a4bac01f008a0194441888123ae1c4492a8eed083e3df2465d1e105a3119409280070e4a0ef40d183ab034a38f47d38f0d003e040402282d11f8a232c7ba91e704de3b9411f89d9022e31c4146861d29f5232e0228101003e135424b8065110622048d28711089218744a5821529ba39b2168c0450202007c0d181a50e5209fc92a88c51192237c1bc82cf00ca08fc24b8ee523ce3dd2092c0070e4a04941688e3d1f8a232c4ba89f31e1a011492a88c323ae53c401c80371eea107c77249f38202) (q (ReplayFast.packedGroup 6 0xef41d582710232057a0e2c1a3034a017400d41378962305a038c0f31dd23de4325802f0a0616942db84f7020e39c40058e411c2606640cf81a5069603ac24b804100ca0a744418885047646948eb88b3017e0c8c22581fb0062134426383cf1d42151c1888139026e21b40388119056e04fc12781c5119a07bc30088f88697140c7bc81071ce203cc774800b1c82057c11d80f9092e010414ec64b005e498a083c0f31dd2002c7208503034a06840838f3b0216057c11d857500ae0d2c06f8f7904f60a7414a802f0c963f54789866f008a2c7c0fc4575801639040838f3b0216464402a85751e2521ae14e80e48aeb3e5433a8051020e3cec0058e410216122c0d0889101c90d2e0058e41006a068c0d280570035041e0d181a5020e015c00d80f31dd2002c7208503077a0eac15b827102be03ac01a80311ef23a8424b864b042301ac44191a50121041e0798ee90016390428183bd07560adc138815f004603ac0d181a51f2a122c60b8211008e0194789888100aa48c400d803500623de42598ea10c960d2c7af91b51d9204849ac92f1020d08460058e410a060ef407983ab056e09c40af848b182e3ba401180eb0b6e067c2d281a500a219d4a7d8065001e22041bc80bf0e2248c44aa84f713e60aa47e0415f8b6e067c2d281a5017a02dc01a84f681e7002c72081a3034a00cc00d800b1c8200cc108865f01e63b242ba941f1e7503ce0af80f302b2017c0058e410066067c0d2886b1e76042c13080b690d705640798f1302be3e5401f84a10a06042471889431fbe01ac60b80f31e26057c7ca84a1042219d401f888106f21c44918895513e63f043e687390d2618ec7ec42118016390401985030b6e067c2d281a509ee02fc1308f3b0aea0844764457582be3e5425080f31e26014c9608e708423002c72080330a0616942db84f7250a03ac7bc815f007e128407981591c62305c25986530aea08220afc05b1d92015c738803f094203cc789800b1c82140c1de83b3034208441308f3b055609f45948bcf08e22f5c0b1936281e703cc02a80591ce2057c7644575804a033c1978ea11fb24d940e54211806616dc0cf85a5034a02fca1084f682bf068443540f3834a068c0058e41010b00cc00d400b810203cc73884a100163fac789400b8016040c0798e710a0616dc2d2808109fa068c0cf81a5010a479c7bc84d51532006c01b8210810b007c0228065110248c438888830b6e169404084fd033e068402b80531f2a3b2433a928308da058c0af8b2f14ea0214436400b803e040c0798e1303323ba42ba8fc1094618fc8d88f13008a24740328181001546c60798e7101023fae02a8009052a3faa2bac0f31ce202042ba8f132362015400345759dd215d47bc84a1008a007c08180f31ce2019444087112462305c4f9c1a109523e5433a9283285e11b410a83471d92158c13d81b28aeb007c08180f31ce2125c4f9931f1e76245c8d8888b1e260a960228064842306a475040f381e6030c28185b70b4a020427e83bd0756067c1088275022e0a92108c2110a0616dc2d2808109fa15d47ea92650a0616dc2d2808109fa068c0d28c2509aa3de48ee91e708fe0174a288f94a4cb02041de83ab033e09dc6128a9b011a2ef22bac211003e03cc03784a1053f0a5c02092a913a201647ca8ec900c6220c4409231270e0a7a10bd1b50cfa16b42d9805d26610846250816724ca01bc07980411e2608447ea85751d92007c28185b70b4a020427e83b30772059c441888106f24694918815b12aa485413e8f951e761a0496f821725b219cc7e080010ea21f4c1b8934f17ee13547bc52df8a0616dc2d2808109fa0d3410783531ebe00043e98fc126863de496f94191dd14b7e2d285b30076197c19092b188760824196855c8aeb3c4c00f80410942059c4418881234a48c490a8f9525621c4410b83470ae94ac630e86690ce63f047ef91bf09524ddc7bc4575910248c402081a3033e068490a8f9500b606242ba800126ba3d7c0c58ea103522a6a108c2890cde4b7a0add3870e220844064815b10d1478602b94fca383003c0744ffb83ba2dc27fbcafd1feb076c5c34ff18c721a4a7f5c1a503420154074488f911e4c3c7b84fb39e663ebc92a8f089f3b17341ec87fc9ed3046c0724f639e6e124479749b7936e28f24e8c05d23f9241e46989068e770174344873a936f26dc0f481db13a13d6e0ed89e093d725d40cf81a1137e269c7ad81dd13d53d6e3a485ad0b4a185a78fcfeb1c793b3624594509d77108c7284e319e263b247ca8f5f1f5619d42459334992f49ec90948db84fe236c92a4c958cee4db2638cb291493076c54749fb8c9a1a9a215c567085525d608280ff1c5123b624c8c1691bb38f411f8ee48e774ecc9984083810638c2392c17f0f820dd2338c5b70b5a16942d98e35047e4df2323ced104fa3952299ced112d63b92223ca49135e02344fd42a5934e04964f2808d13b1024e1de83b31d75020e11f8ed8800f1c941de83b3034a068409280831ff6024c7d78007055a3c24074827f001b045c50840078e4a0494003800d054a19f404983bd0766088c47682b0812714cc00486ad0e4a001c092800d054a1d1c33b870d01063e340238093077a0ecc22382ab11ba3c22223c0090e4a001c092800d054a0ef41d58647088e09ba323c7470d5a) (ReplayFast.packedGroup 6 0x3c4333849124ed0ce6262815d8c7a1122078c007007e25d479b8e3d1cda007c247806511021c440788ec500b23c3433a894a81e3002479b8e6d1c7a001c24780f11f8a1ab44ba803f003e0194440923101921964041815925e2017c7e6868324d6057413d87b10e250606356881b0e921c2a0aec48f007e007c0328881270e418a064c083000e00fc4ba8009077a0ecc0d0926d29d2039c03288831102475c9188671067209ec15582b100b2032479b8ee51c7a39b4762828d047e01bc436861d164e057423640c992ea001c01f94e900ca22049c3923124da199c23681811caa3884758806f01920574434418192ea001c01f8065110248c4333846d270e220c0c08e5b1c523ad4037886d02ba03220c0ce170cce00240c08739125a539c71c46719f223cbc33891ff1db90d7e97e8fc881cf49b47b1848f1f2238d4251849d1f1a3db4073835e867353a4936808312ea0ce426386a9091e19c45de46a992ea020ca748339098e49b435447519caa49d477646a9a9d22ef45e99337047e0af478f44c79ec63cbc79b8f3f0cc649ca19cc083092e53a49368007007e25d400486ad0e96039c19c8f631e6e3cac032863d11064694224870d098a18a49ad4339892e00243a58975179649b44ba81130671125e4ba84c6810725d400380570106131a19cc9d9057a27b2041c00700ba0ce41d98057077a0aac01f800f0012134430080831e1a3b4477d8e25092e3c02300c4a715f1020e003803f01063cfc7e28eed1c8a3df424bc49d0301020ea74926d000e00fc4ba857511920de4032849705122ecc3008083093a2372300cf37093a3caa2bac66f24aa08541448e5a8ad73c3478b93ab1e01151e253843a89a31ab4340874b0e19125e736849d1cc10d2e7348ec31c723c24035801f00de09f41a54339800e015c4ba84971e6e0ce4263c11713cd0ce6714800700ae396c02e8efb007e002426381c706723cfa263c47f093a10ec7954497800e0ecc02b83bd00ba0aac4ba833929fe2f2a21dc4eb23b90ce61d9800700ae0ef402e82ab00121ab4340870d0e96045c4f542879fce3bea141c3bd076601541588220824700cc0914217877a0ecc43993b926b107c61418f4d1e7e46d475a867d0c9a0ee42d98f47042e1f6433588111e5e3d0c3bf856b0ee219240f842838cfa232a0f8c9770d5218d2005c03b001507be32b84a50b6e068c2d685a50b66069401c81c500364df402c86671d62159c027891f2396478c230846309d612da0d6c7211b8506ae3ae867d13f5048e32c826d040d03ce278928480e30eac2d286e70dca195440440638cfe1c32005c26328f900260048f95008e048c7bc80631dd200bc079847f00ce03cc0048123096a3e547bc847f110622048d29231267e49bc038400982463de40318ee9005e03cc23f800900ce018c774800b1f5603cc2558fc102463de4325847f11060de48d28955267e499c7ec8fdf24161f340ca40ed821e4642004c0ed1d42002c7d5803f008a01047898e71038a4644018810f001103b60318ee900163eac07984ab1f82048c7bc864b005e11fc97d81cd122e00fc020888b1ce253b4035406382463de4079847f00163eac0d5800f003a00cc01b80091d4206b47ca84ab1f82242c0768917111614040318f13008247f414a8e7081db06ac00780331c8203ac07681ee835b06ac02380331c820074079847f194606ac0798465024612d47bc80371d42152c023801d08fe220c8d281cb03e23f620d5c1ad20ca03cc23f81ab1f82002c7d584ab1f2a011c0d68ea102463de42a581f18f9624dc00041ad83563f04079800b1f5612ac7ca847f02463de47ec933f122e222c02391368357048c7bc863d01e611fc0d1819f034a009400d803f039a3a840338883234a112c99f854306723f620adc27b092d048e079847f00163eac1de81a30756067c0d284ad094e3f047ca8667024639042768107006a02fc075810d022239c479d827123ce01ac4408711246225ac0278f1300b23b22091c00b1f5603cc0ad81231dd2197c01d801f094e3e5402384ad1f8211fc033837912aa25e47ec843b032d056e0918ee90076002c7d580f3003e129c7ca8047095a3f0423f81a3033e019c1bc895512f23f642ab83388247002c7d580f3003e12b47e0863f094e41e47ca40f381e6305c0918e7100ae131a091cc1701e6048c764805b098d048e1888f7901e6003c0058fab0246008c00f8ee91c82197c8b8412386223de40058fab024603ac07681071c81048e0d092290a8e134478983111ef203cc01f800b1f56384c0cc83ab033e16940d081111c82070c037806114ea220c4408885035606a40d6886d02b622cc7508123050e0a0c14493fb04323f5440689870eae2cec3fe8b39106e20e40f845478186134478983bd0766068479d82ab04fa070c59444d1982e03cc02e84c7891e3e5224bc71104290d2e0ad88808623126c60b429f8ce645ca0f7d1911ce103ce0798fc102bf129460b4107806a13b494240f380163eac8e98f95018f123c60b40719fb21f2c7ef400b894201c40058e41006a031c0e28f1302be041c738804101f203cc77480231c260664032946f02ca3f547e086810ea24d3a063cf950916041c738815f01f203cc7748023034249cc33686751faa3c4c14b8b3117a6031c14f415f820e03cc0058e410a06)))) (q (q (ReplayFast.packedGroup 6 0xaa4236c0450f590e0e0619191055203ac08686630e463c24022888e80e3037c001808300ba0714018807101d611b407b83832322394a236c0eb00ba464407a8e5a87070e0c02e80f711ea0aa21c1c1c5006600c402e91ab08da0e0c799849581ee39a21c1c0eb0012067c27880bd04760e0c4d18e5488db3a2407b8e5280e3020c00181c5006600c4344805d0c7a037c00488b308da3a247408e99275613c475286ad23561d2c729804124ce0a74754823b24f601c2236c06b11064694485443ba3fe195411d935a855316dc2d685a50b6639dc0788fae83df3b6431f8f7d0cc622cc34940df81be020c01a850301cf12e460b40df81ce000c0418009034606940e280df098a13d423682a903de01944418881234a1c4426384951e0225ac00d80570a250aa604180e701be11b400181c5055210ea236c009033e06940758109016e11b48cb84c6887707bc03242a9801213d4262888306f246944aa84c7092a0aa478041ef8346069408340df8006039c04181a3033e069405f9285047603ac06f91ff117a0de40328107807e006a06fd28501d600240d2819f017e09b40e28ed31da21ce4022866900ca22041bc871112aa25ac9b5936901bd039e00180830012067c0d2801d004a008c0d681c502121ce406484f5017e08ec1368ed1276e497406fc51304f64782064c1231db1000e04180090006032406f801d004a008c010843b020e140c073819f034a02fc13688911db1041e004819f034a012c35480bf04da3b64740865708c6155c0f78ef10a66495c4bc40df8012067c0d280df10f222dc07580b901e602dc46e823b04da245c0838350916f21e406f937f116d2376262815d009522de004819f034a3e3427880f3021a02fc732823b04da010476e8065116e47fa43cc8790a060024448c4b71b8121e628194e481bf0024356800f006a00cc4488879098a029c06f91a502ba3db40258ed902121ce470b48918066003c2db85ad0b4a16cc11d80a501be475c8ff937d020a4dfa06fc0df11064e8206fc1a50342011c02280411e0a399415380de90f300cc0188035033e02f40758879110601aa43cc00923ae21e4748939f1db21c5431f81fb0dca0c6432a8f8090f346949bf890b1d290326004819f034a3cbc02380c9035a01944418379234a475c4aa846d098e02fc94c92bc898f131427884f51e661254795446d801208ec13691ff1da506b60cf81a508d903260238009033e069407580c9003a009405c84f51e5503260758009033e069406480b901e602dc26284f51e6608ec1368f2b092a3b4c48b810790f247fa064c0eb0cce067c0198ed3020e00d479592990cce131477084488007020c004800301d603247978f3f008e06b400e84c6835b3cfc0cf81a5017203cc05b84f51e6612cc36c81ac898f199c004819f00664a6476980731e6613c4083c0bd0476131a064c0eb001216dc2d685a50b6603dc08480c9020e39dc7d780f3001e4642263d1ff246611aa083c6670012067c391810700964a1405e801d006a00cc11d8ed90c7e50fa083c667008e4a2c9d540c98012067c7cc8f8d09e203cc08380bd003a00cc7b6823b1dba4eac8ef91fe8007020c06484c700064dfc7cc86630e4622449d588b392aa0de403548918012068c0d28f6d006a006c21d803f261121a611d80be8d53012c0cf81a50a2602e405f810d04da01a2025c4f109ea3dc2001c0090346069400e8003004a008c354843b009648ac289443b8b6e067c2d685a50b6606949be843b1ed91aa60cf81a51efa10ec7764513833e0694730843b1ca9131e0418009033e0694263846d803a11b2078c10d232103260418009033e069406480450cd203c47978f3f130a396c0ad927308db00940118f2b1da610ee27a816784da02fa0adc045001e0074a7d40f18192011404180810332033470a80f1001e007401980651dda059428940f1819a38540228081001206640cf81a501e213c407980bf021a09b473a8eed0046059403240f1819a3e64004819f034a3ebc39c8e171dda09b405f80e7982e13d425940cd8cd2011449740c98106002477d8f051e2e1c8c70b81231da1020e004800712ea00fc04180c900aa014c06680e702b603c47128f051d66007c333892300c903c600380c900aa0334004808301ce056c029803f12ea19a40b3801f1c5238d470e80f11c8a188499a863b1c5a1f3472441678cd2001c01f897500ca2204388936b02ce09fc9398f2e82cf19a44ba92731f31056e003803f12ea3cdc71e8f0d1f8a007c82740cd8106002406680e781ce123c21d8f90819b032406680090d5a001c0298055010600fc4ba815b02ce38d47828ebf003e0194440871126d64bd413d80631f41059e4ba8007007e020c064805500a6002435680cd02b60eac0cf83b30342059c71480f10cfe018c93d80d71ca21cdc21b924682cf199c8ec415b9f2238f47868ec5003e19d44a180651f9a22040ad8062819b001c06480cd01ae25d44f340f19c7a38747128e4d0922250a066c0c900121d2c0d08f688193020c003803f12ea002406480f11f223cbc7328e3500de10ec0b3888106f21c449c3895512d63c14066827b05023e6434193530e9611b20c0c6710302484a338c5ad07660ee42d9877f1002208a236cf2f27b23e3221dc4a31f1a11fc24e843b1ed903c6003803f12ea) (q (ReplayFast.packedGroup 6 0x50e2042c07100120214250849b1e6618047954085810a015c72d83b300e207141de82ab1df60114001867b001202cc71481c7012502ce04283b300e207141de805705563bec02280030cf600240d6806711021c442ba8093a6e23cfa042c07129e1020e262886880e3003c003803500e23cac24d800f000e00c40388e8900663b4c01a8f2b00060024041808528763c9a041c07101263cbc0078007006a3cac0198ed30c9600c4744801d000600240418efb1e6601140598f3f28de396c8c880eb01e102ce33d800f000e193435687470191024e0078007006201c474480331da600d4795801d0012000c326804702ca3c9c042815b1df63cfc04989851cb502163ed935903e101c60078003077a0ecc042867d016601c4a7a416582ca4bac45e40df910622048eb923108d6187433681f91dd901c60078007006a01c406f8181034249f20c0c10d026d037e0078007006a53ba059c003010a19f40078007001219343568747016649aa042c08500e2003c0038009000619340ad800f000e00d47808f05090a007478b80930cda15cc72b408580e2003c003803500060024106804529de021406f809329fe0604440871124aa085433a8f988303007403340df8eb6003c003864d0d5a037a042c00f000e00d403894ef0012000c3268085096232520adc6ad0e8e037e33b80c98c6a02ce05980918d5a0eac2d28709192e19c2042c20d003a003c04980851cca4f4473a4085808a03dc03288810e2248c492a92151f3101c60078007000600240388083008a19ec0198031006a007400780090c9a36ac04280911d023a640848065053a220c440823b234a1c441919255098a4e047524091806a36ac02293bb110622048d2871124aa024401980090c3a192c10a8eed04f619341d585a50d5a1d1c31a870b030202ce37080b30dc502166d5804500123a4476c8f7102124eec7e882a111023df47c087110d5a18d43b98f850ce6252ca7d8e6080e3000c00791d3010a01c4001867b001e001c0198031006a00242d683b30b4a16cc2ad80df02123dc474c80c90a96232c10b87db104a3ebc7db8fbd1022311a06fc003001e001c0198071010a00d400e80df02b601ac4418887234a475c8f481cd1e9e50b476b41cd801e001c01a8031006603242d985a50ab600740e68ed90a96072c77887d5075616b41d985a50866184477b84230c0a36720e6c31302ca22647c087d524763e220b2c64b1265056e2d9800f0cf600242d6815a81bf000c007800700e2021400480310cf616b42d980df1d1a056e8da88cb042e15ec8d940df801e001c01980311d0200d4748864b1d320074001800900d6220c44291a523ae237c19181f9098a08ec9c0800f000e00c47528729077a0ecca7a81a5034203a413d86f881933dc474c806928763d5a042c0710006003c0038033006200d400e80091e023a14768864b01063c24084946d00d5020e33d875b095627ea038c00f2736000e00184a50006020c004847f1b82126c7ba40038106000c79b80711eea00940b28f0d010a3e4406481050cea0114032815b0f862202064c00302ca3c3402280831e6e002406f81231dc9021600181651e1a01140418f3700e23dd40128009033e0694042800f00ae032406f8e6d00ca3b94441888104da469438880bf2666066626293c6810b000c04181a3034a06640428ee48333020c0b280031e1a3cdc02280711eea00940cc80651106469432580df00624bec74e41658006020c79b80711eea05940e2805d006200cc74e8ee50c9608440ccc0eb01ee4644736416580e200240cf81a51f220594772826d006602fc27894e482cb011c0388f7501be00c474e81050c96011c01280f1a8da019206fc0711eea192c0128009033e06940648065053a220c11d91a50c3e02fa064c0eb021203cc7d340718012068c0cf81a5006a13d46e080bf250a08ec13680eb1dca008c0388f0d038a006c7c8803f00aa01640328e6d1d8a220c44091d7246207e493a92f10c923f147e68e7b06bd01c601180eb008a0194441888123ae1c440fc861d12960854736827b021a478425b4003810600240cf81a50006037c038801d004a008c02580c9017e0734136835080e3037c0018083001201c40b2819901e20594004804b038a46ac01a8031006639847b88f2b1d223b6402080f700ca220c15091d708763e020ccc0830006037c03881650332071401a80331e563df439181ef01d603dc8c88e608333020c00180df00e2059400481a3034a06648f381cd00d23ebc7998f090c7e11b20cccf2b1e020e0c0228f2b1cc203dc0cc8064839b195c95341999e5653fc26341658012012c0408199033e0694007803f00ba015c05f9285055209b407586011db201947088f0102ca3982038c0df0006020c00483bd033e0ecc0d2843d00e20734007803f00ae0aac15484f109a203cc05f80eb047609b4032829d1da6191c26342a99e6615ac78441cd80e2037c001808300120734078c0f11e12011415440f1877a0ecc26880f105550aa62998669055253ec2b5ce6901ee53e44b542a980120ef41d982a88a6700241de83b31df63ccc022866905531344a7d82aa839b01c431e843d01be020c1548efb008a53c401881cd1d11144e14e8ed285530e0ca7f82a90082131c07b8064898f22041bc871112aa4dac2b542a99cae) (ReplayFast.packedGroup 6 0x1d4915416b87c6446c19e41678f721f820b2c5df0379056e36f920c826f1edc9a04135883217f406088230dfe4d02094c419272d047e019826d0415045e012863d20f1041e1ad839d06b103ce011863f20f103c6094877681db01149b540e98c7a500c99f40df80725032064c639127d02de02b80ec81671ab4049c6810e11024638487b9227502161a6889a810713ac370407180a603a2037ca9b0097076c598403f8c9600bc049400d80a22612001c009000601c401f800d29de02cca86400d810a01c40018009077a0ecc0e2806f000e25d402b82ab01be53fc025800c80df00fc23f80091b8236ac025c03f08fe0024001867b0c9a329201fc003012200fc2558c16807f00240018071012201bc059875b009602143268f6d0106001c4ba803f00ca220c44091a50e2202dc02a8f0524aa3e6435686770e1218d4386815b04f61b840cc8214816f16b402585a50b6e16cc004800300e202440598f6d010638d4042806f12ea001c01f80651106475c20f937d110e47a444087110c9a047c7cc85751e0a19f4104828306160d1c1c483811ea5020e004819f034a13c4079810d017e03ac732826d0082020c76e40918096021403880090346069405b80c91f1a042407881231dba008c0488f990e52045c7b681070105045e00481a3033e069427a801b017e00fc02a823b00ca3994442828126490246064804b0012000c05b80f10cfa19343568747012210f409b40f1816e002409180c900963c1402280851f1a042405b80710012000c3268edd00460194440871124aa3e6435687470cee020c048cf6d09ea1b8404886348107008c0328883234a067c0d2829d01060c8a064c0710346069400d80b7000600249a68071038a02141de83b3007e015c15580df0246032206fc67b26e103260b280df01923dc47d9802529f1037e0cf81a51dda3df4011829d00ca08ec44180bf234a23ba064c19f034a1ca4064823b017e131406f92552896231206fced11e02008c9b283228193236c768829d1e0102de06f8071010a012c0038975019202dc01f80090006193471a801f00ca220438880f100aa3c1492a8f990d5a1d1c33b813481e325d41de83b31cca045c08f8f990562502a06fc00700ae125a064c03f1f1a071402d8057069502de262800712ea02140388009000619341de83b301be02dc33d81c500ae0aac08b8a0d29fe1ab43a3870b019218d205bc007007e25d402580850006002471a80f1003e019444288fb016d037e91784c5000e00fc4ba804b010a01c40018009095238d400f8065110a23ec08f80b783da3e62025c08500e2000c00481a3033e011c025801f004201bc05b897511e253a470c8e39019e38b40358881110a221c91888fb23d24ca4726867901be0c840ab84c5061607b4722874724f63aec1c240df800602dc025801f008e25d4035888124624ca47268679110e472c388800900e201bc71c8007010a150c2c5858f0ace181470e8e5100a601643ac927b030102de004800300e2012c0378023004a021432680b700d23b6408484f508c6150c06f41358e121b840ad863481bf181c03593df110d02de091800880df008c012819f034a02cc4788ed909e2059a025c04700e2000c004819f034a01bc02580b7016613c4079810d017e03ac11d826d00ca22049188751053a398493a8f7c816f012c0378047010a01c400480b7024604d40b28065110248c43a8804700ca220c8d28009033e069493980df0cda08ec05f84c509ea0c8c7be41358346069491540b7877a0ecc0d082ad035a02dc19980e4816f06b40b29272809701bc0428009000619343568747016e1b8437184c509e213d411d826d026a002427886770e8e1ab4386827b00960a9c0b5816582121252025c00909ea13c4262804702ca0424784804b064e45fc1914165808e019414e88811e021c441934135808e0d4476c8109026902de001867700121d1c356806f008e1194038864d077a0ecc04880b701d601944418881110a475c38888df0e1a09ec193816524d60aaa0b5c04700ca220c8eb816b03f1059613d800900e202dc0758085021a0a9c0b2823b04da0b34768842703f23c8c32488011e35059660b819f034a02fc27a84b0816f067c0d280b90dbe02da048c6770e8e02420adc6ad07561694338881b242501be004800300e201bc08fc64d0cee1ab431a8747077216cc08f877f0f2a1e44104926d0dc5047e326816480df011c4ba8065110e47a444092310e22220c003808500e20024001864d0b6e0ef42d683b30b4a16cc0ad82b1030219f402c92730c3a19b47228e771d960a34037875110da082408f822106162464168415b92ea001c02a815a835b19b433a8f168303119414394ff064d056e0fb92730cda3c5a078c64d0d5a1d1c33b86350e1203262d683b3077216cc3b740858012021406440938892465c0fc408581e23ccc0048071010a3cbc04980030c9a12c40ad89751c52007ca2892531e7e3d1c0b2c6ad0e8e471a0adc00900e202147978093008e000c0cf81a5035a13d405f9285047609b40758ed300ca494c4418f4723ae07e432487cb1e8503c60048071010a3cbc04980470006067c0d280b31e5603c427880f3017e03ac11d826d0a2503c60128f2f008e25d43c58064819301c40428f2f0126305a059c4ad15f1024e23f84850916))) (q (ReplayFast.packedGroup 6 0x10642fe81d306ce4f94060819f0fde3cac1e1807b2642062c0db4e1580223852799c011001e0382797c6dd0f32201a795c12d2535244e1e889129e0b529c0a18f0529ad244e2e489129e1319543d34b9783be2e5a576c5df02923c22542caed03ca077c5424aed95da07645bb490992120a1a793c3cd06fe10ec791d16d246d3c7e3d192429d3b08a474e4f1b82c623fa78bd27d12ad3c4e2fd92fe8ff3527421a423d879e08f418a830d0ff107160e2829529ad3c361f08ebe86370f1c18d4f09816206e2782d4df11093c060bb81908b2b099c17743a1a2961fac2ca83a09df70f343fe4ef7a31e537c14e929f29b53bc63429244913716a444d4eed91563ba611483cf10e13b961ef94008fff0f4c3ff491f84520f5c3f4919f10e20c3448f4ee192d23b8a76ed2250f4d056e1f5815a9bc70fac6f14ed980fa14c62eb84ff0a6213f276bc6590dc13b4e00c801701c53b4622b803c9d971ee497f4531889a14c23bec77d0a7e0c22182c30506e53b262ad855d0f3e117a183c30707853b161e9866c9d871e1448a4ebf8bb240ca75dc40b27153ad61818374900b1b544024eb38f5624ea758c67b0c693aa63cd88049d4b00c481c93468a7714ec29c83089d430f0c03dc2a300f53a761fd86f10bda3f8a47fc3ff0f564a3c14347f991fe264c3fc4223a9ae05dc11181c49d33194c1044e95860a1e4c92c428f851e4242748c7c102fe15844e8857c9d1b194c1394e898f3e1e4c37e4e858f3e1f9a740c5cd027244ba73dc537259d39de33c87c69ceb00eca154e7188120b542194e6d8f3e18d2734c033288d39962d484f89cc30f9c822470390861c0a382c3e70722526237ec7050df9396e34187089caf0f241274e5587ce21a44064e5385620ab402a927c9ca3005400780ba9c9b052c18b9480903b137440e893c9c9319fc413801a9c8b08cc04f938c9c831afc4804e398caa1b8a71ac059055d38c643d873c9c5b4afc3fc4e29a57e0942712c6590dc538863f993489c3b18bc3714e1992ae0164155478b8fe21e2a4abc2b112ae0aaa70bc4191171385600780e280f701ec90041558f46176c0aa4317867e0c5c19d433f8676197419f490187ae093c95f87fe82ab05548aa48e98b961af43ff4869867a19644344599849e04fc46a859909bf240426f43a187f6452c47483a10431384e206884f2919384635287e69b57102c0ea46058bae13da1c1c3d707064afc302422384460dd2652c86105d9325e2d885a30ab5164e28682c308061bc42c94c9582f64ab25fad0dd08652f2e2058434963f1a0c385486d8b52027403f453d8a7a1ecc3ca886c95f303043e88706941b074c02981d493e7261c8a5828684471a1c11149eb93320a1a4d1c5410b71041e4758106930b103421a497988fe1a524bbc5ed0a011b4e20a916e8b171b4c2c54813879a1fea2cac59510290e861d0881292eb1e8c0a9834092d719fc3e349658d72093a4a5c6770c6904d606086fb0269250e36a920c88e300d42ad414180a6063a09ec17d08e215f2002c141000a04f249fc59f0b5e13fa381c703018124ce4c49312925f1674a03422380aa088a496c7f304620f0a495c3e303fe1e8419e492582ea41fa491c1f50f020d0248fc6bf0452092a48ec16f2749246629b92cc87430e84142835491f7068c17f916e85170a2c1d0835c910b037444248f583fa053c1a048f183ea0cea477c8d31145237645c94809197146c93448c5a542003c94f48b983aa01d43b948b78bfa458a459c34b0abd227611282b4913712fc3b948918c5249c2447c3b707520cf2442c0db003521e60a2801a90db0c043bf4869867a0cfc01b82068ce3175c22686710ab1209e11982b4900300d425c47c3a2861f0c0de47c5806651023e1c03101751efe0de914300624a7a3c5c30107851e0e363895d11711dce0e981d500a6038a3b7c03508c51d460e6806301811cd60fe82728e0f17f420c88268dfb1c1c31a46058d86181237cc8d323191aa6019941e86bf0f941af46758d7a14343a2866c8ce316bc27b466d8d7a51e2325c1530abd191e226855e864b0c9413b461f8f06245230ec7b50f7e18d2302c08b049d16de1f291428b170f8c16c81ff045a09c22bac6fd0e0218d22b9c403229907b641981ec81d3129407445558cd23fc205bc0b70aa915ae02280668a67123c44e4513891e494a244c5d3283901ce24480728a03100ca1241ef881607ba064c663019113c615f915e89a30f84a4d44c78a6e52e2254c0210f89125e1f29306892b0fac9b9448b894a1402235c045125500b601692fa851b17c4146428787fe0a1a0d6c3e703590c9e02883268877171c492441f8cf64d3a1cec49b267d072e01681ca86c31a041b0438387ae51821b8c3e90e690d7e2ed907486b7174c9f4435988164c2a1a8d151244d0ca61ef81ba823f196408f40f1865203c206fc65b01bd0d2e01d942086670f84a3d43238bc2532a168c05d24310b3601d92b68553102ca6942a78bee1852150d1dd1b8209ba14ec1bd29be02ea146c40510290a1e2f68bf4850717d420988228503174428f861084431e8c2ae421787d24f5a108c0a92901082e05592a283e31c0c42380c083df0b8421b41ed87f21bc41608964839b17f420c8822838f1e8c9f641c582ee10441b841ad8f3a201a0ccc3e10816526a0c0c2ad0562) (q (ReplayFast.packedGroup 6 0x46fc8d19059009a011482d8061042a1cc4075827b05e2414282cd08f0e3202448464c4f891e126c87390d520de43fc8df802320b20e8c1a3834d2346422a624d1010936313c881906f21fe20e40118c49286d4406247849b189e4404877910920e646fc011905b07460d1c1a691a3211d440641588390fee304c87587b908e9437e3518c16a1b30bf4495506d83b62ce2752c5d112dd375e2e8945c98a31a8461c4c4998920c5483987f720dd313e86c8c49a1b61fdc86a4bf58b5e16842ac4bf1996e1b0c6eb4be583ce2a1a54fcbcb08720f7417649678b624c82451c5a70c211f06624913c8e7f175c2ac424d85a21f048d140b58a9241b2017c6510c9a1a8432986a30c5618b43e987cb0cf21f3c346922b049a00bc39f923b0a42174498182ed2466491c4b78615081202d42d4949309fe3a940cb473f849a17441ee873f086a101c922473f87ba1034270843305aa1c3205ad45d08d21f1a017c68d0f9e19e43e587d30c561a8c32986a10c9a1944915824d0e7e2f9461b802f0b0e305a017c41d005e1afc61b8bf107ba2fd44b385c1056e0b546288081016a437c2eb855f0ab204cc2d385af0a6e181428188a30b0a48fa451ca9f17ae0f640d888a310f61d0c37686f123ee313a86fca9d03ce27a2628c96729a12fc65dc8bbf0b0a175c8808bc092cf02b417082728e7f1a343e786790f961f4c31586a30ca61a8432686512456093460f8c510b0e1614621922f18950936126873f12ce307c6218c510b0a312c19482a91542077459c496792ce1af420e802f17cb20dc61b402fa27a437c8449103062a00bca19889892cf1cfc60a8c2b184e1614614832905522a640ee8b2e8e7f1cfc3c48967248e2f924b3cbf10d7a259c60e8837189315248814967887e49342c3858318aa1ee4624473f8e7e259c5f8cc1f0b0e31424b3c6bd227a43fc41b843f18391cfe60a8587185509369198c17248e09345f28c2d184e1e2439f86bf17760f747f0949517a21034618870b10561bc48a0473fa27a20ac2c18c310f7230a2126d247252a140c9199303056e172c5f8840d09c2523c3dc84350dda0f141ee925318862fa454e8bbf0d7a023439f89671142467c4c481b1049a0c6447452538b062fac6258a9f17821af44494bf1a48e495c21f925318b22fc435e878921fd495e6218c4717d21af441590df21120c5489e5253887e493495991eca49b1af44159102a48f4114a4652338b9e48ca5e3c6c1178d49164b787c6a4571f3c32687cb245548ee2e8931b0c2148ae9158c3aa46715642d38614a45f175c880522b87c2201a1a8c3c7058e1afc1a8522990ba2022913c5cf22a938461ca88611c214896008800f1ead4866a7186e10fe64e8a906c3e110ba10da900c2fd070e490a8fec4150bfa4f948f3c1d302de22128f1c857292141d63ce9074a3c30b1c21451df8daa46d28ecc3e110b6250a8e3c37f08513c3642b8f0ca36b214c75451b38fd608a49488500a36310140e440b7827602da299c0230a653fae1e58fea9e5f0fac7974e6d87fa39b248ec147123946ae2e782a683df0f740f7436180b60d828cbc3bd00061ae41d58274a323008c03445898be216227f1c3ff1fc546361f4936ea2ff0ffc665517387f20fd41f98cd4a2e305fc96a48b382a61e8c4598974a2df17a42f58b3ca2bf24f45554feb87aa3faa4bac39312e9453600a800f017d0bfe0a282fea253196c231511b8bd217ac4eb5091927a27e26bec41b078535ee6bd85811af911ee02d847aa0ff1a2431a476f806a117a27ac4f50edd30fe4448576846f08dc35b4c1b987e30642c08c1a987f161c2c28c3ea0f316bc2d0855ca0eb0f9c40650638576324a634c2bf058a31a2827c5851b3541161d783a5067940e60a58196a06701148b44ffb8032004c05d4ff18bc220327f5c3d919213f9e13694be8a7f196437442ff8a7e0bfa7efc93d15913f667e2924c9fab126c1a44f859f0a27021a0d1dd08b621bc32d83409fa317848c7807505393f36327865306790d761ff928d06b93f265038a1b0572291a57fc5c30b7e16f457f4fc583ce3f060f08a748f2f0f9c3cb880c9f7b0e4c0cb49018d8608a448040a7814e006a17fc2ff28853ede2e085c30b7e2c0a51cc5c10b7e295a4d7c9af1472079c57149af83d607a44d74fb39f5e27840f38a949f5f07ac9e54fab8e0e10648df81d29f4f2cb40f18f9983d229d258ac5c10b8616f458a4b2d9f222cb243cc03110f13e567ca8ffb15c93e560f181e914f93e460ee8a949f1b0f8c8944f818cae116a3b7c6570edd3dd61e583c9079a2ada53dc18f065a06524d6ca7b135a07a40f189a49edb283c15c89fc979b3db45e68f81176d3db67ba8f6c82cb02ac0b24f8983c607ac4df4f85927a27527c0c2bb13c13df62e085bf0b7a37627bcc59f02613db67b689da9eeb0b1415f8bb29ee30f241e68a048b3308a42cc4f6d857227627b4c017001e055a736c5ef02c607223c9c7931cd9233ea3188cf0a013aa62ec8ea89c6338c44ce4f638646513ca2f4f5f84ea00dc9aa4f57a372065a7a9c6c1011a09321b3c3671dc93d3e28091890cd93d368c487fc9e8f0bdc774437782f6086c1bb4f43a58a080c0db4f3f879a19d2263c5db098d26161ef89849e7719743d34f3786d60f0a795c0af029206da1b5c36b1e550d9e0e683df1796) (ReplayFast.packedGroup 6 0x3f3c3e48c52926b159449a893698a73d741d685ab076a168c7e984350c2a18242128d9c98871594790461f8c3e310a606cc5318192c7e3ab8b1ea20b48c43f987f10c6a1a1c90a8f02a203308460c878917c51a3e110868e981b303460950ff8846300a606cc0d21d720b460850df86e648b286dcf0f0f520ed41dd8f5d06e60d3c5fe4b1f8fe61fbc14b8b1ea1af3fa48328ea6a11b41fc84650d59d4641947ed50d39f0e000426d8e4e9ff33e2c99f8ff89847308c60f86f1179d370e6e286f11b85423e3f987f10c6942361108c16a0ff194c3f987f10a8f1a7c31a42218a8e39d423f894502a60882838cfa31e0e260c7aa45478a8e2a12065c677019513de2da85a309f2048c27b5019891e12847c742218b4616c4110496d891e3e4a320c4fd23b9151e24d901508fe1fcc2da83c10b56168c2528f770cbe39d48ee89211de23c3c7e7826d001613f47e185470c8240647e5426da02a197c4908f0f04da0d2a27ec5b50b46002c31284fc8a8f129480a849b1eee404c3408fc70b56168c3f985b50782197c7788fcf12423c3c330847f128a39d42a38fc30d5640644b68fcaa0330c2c19789831eb925b62a1830b0ee21e3c4a3896ca02b194c75850098fe61fbc34090711e771d5c38442d392a2237c21082d29d6f010c811483f9e8a1a6441f894e9d171fcc3f787150e2e1c247a04e5d804a4fe2490c7f30fe241fa233c56508cd020e3f987ed262a1a6438a87cd1242480c7d880831fad24863f987ed1e7a020c79a47cd8e721c847a0468b893a1fcc2da83c10b56168c3458f211de2196432e8f151e3a1cbc348d41107391a2e24e863d004a1fc43f6866524ce23044a78e87234a0cb434593050a863cec78e44a38212128c809868112423c62245d0130aae18ec2458f4509464f62345c63d093a4d5a2abc55709461a4c39c90148aaf3cd47c786811f621c8c348448b8c7218ec7ed8fb50a8e3e7a225c7f30fde406208fc669008a4bb479640e38c7a1fc43f6832f0cba1e9c2a1844b00e7464c047406b80d6404c076827b1e624e9c7a280730f9a402434540738cbe1fc43f6832f0f4e155c2458e8a80d7404c022894d246201ac7a08681262e3cc2035c0ed04f611ac72e806b1e6a1c84039406b92aa0de44a6866900d603ac07180ff1c55038e918865f254e01d4798804f26f2014c75b407392aa0de44a7895b0cbe011433487f30b6a0f042d585a3211a0b3411d80e300ca007c0108e2b1d16047c79e86390d5601cc36389151e62131477880df1e921dc47a240e381d6040c715811f00ea3cf431c80731e62015c071508d865a3a2c0109454a1171a4c9ca82a4a0131fbc1bc8955201141c63f983bf076a1fbc340813b05561c4a136c23b2026197c0228f390d023f1c8388e3f04da4a9c7e18fa920e71c7408488daa0e3404c3408fc70476011479c83bf075a0204080827511b6151c3948fa89d631fcc3f88eb0a0df131482dc03304c2042c94f502d8ec640b272fc7f30b6a0f042d585a31f0e3bc47b74e1b803e008470d48c99e2a000402284a522d11246809865f0fe616d41e085ab0b463bc434084911fda1c5c0004491a0261a042488fd71e3218e402284a5113d124632f843d0e2e1c8482d8fad26be4a9c4648e4306f2007c252856a801b124402287ef129a25543888379042a09ec8fc8f65001a397c029932d0dea38ba835c4db0891416e7858f031e0e151c78a5059808a227a816c7f30fda40b2828c7f30fde024a816c2631c49408e24e9136950b126c2478f6e936f26b454289b6a043039403f40519e1601447c750198d021c4a80ac7211e621a047a050138fe61fc432f86348c031a6490187391fae18047d849978fe61fc44cb86350cc21a049f192031efd40467eb93ab1ef5265e32c865d132e19a478a8f1d0e5e4cea4cbc99727b63f6a806c6670cd23c1a804c6990e2a1c3a800c63d0c763e0a7ffc9450a320c82734c3e1245138f62408c168b1b00542614485a42216e207bc52b0a3e02f43a7874b0eae149438a80f7090a4064808901b094a17fc2aa8953239638f480a868108ea158c2c64e3da7ce1552242c52b0a4a38f424784849c7b14ac28f80bd0e9e14947348fff0d02402c23a8015001e17cc90884a51c7e38f424d902108ba117c95a865b244d3ffe25290229cd314ac2928485820a292a07bc52b0a3e02f43a7874b0eae149498084851cd2405425289e301ee04847ff4e698a4a147c29587570e961d3c05e8715090a199c2488e69203618e4349895506f2045c299901323ba4022734c5250a3e14ac3ab874b0e9e02f424281050922278a242d301205a40648118121200203dc4ec89e30482121480691dd2041328ea46815698a3314453786c314a9314636086bf14ad313e1ef81b68e9b19dc3a686a698930cb496249718cd2496a1f3c3e70ba6514a4b0c5f70816074a45dc32f1cd11f1624787c4916b1ca446d47c5893643ba3c6c7b30c691896130834a864f007c65141fb84c21f12048c4db005246844b0404d84f60c9a017d0df18a200bc328864d0d42194c351862b0c6e1f4c3e586790f9e3124627848f093607ec312804d21b61c64869809121ad189688490eb0e32024488241fba0e641ac38c809120e10136011831503f60e8c45a88bb117a0d1c38891e912e20de41c2878d0c4a013421290ee809b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e4027822104c21a4c4a689550e220de40ae8f830cba248472f935f1e05057631c8221065a0884012815d098a242c2b5902300820ce4725905b1cf10ce632e9065067109867a88f671216419474741ff80e6007401480ed0e2e198c08f86ab04421e0431c868d0fda07fc62b876b0fcd07fe3c085b10b4615648d287f71ff21dac30f411f8cc61c5c31c8221281d03b60808663003a1c5c0ff894f129a1c4408f84db0d76469400e8639044203b42358f031e3a0cb40e58e271d0e098462440ed803a1bb48d286c50d7618e4110868f0dd215fc07646e99e0639641968057265a389a362c63904420efc1da827b056a03b4781832d004a389c837815c8d1f18e478e868f04f603b235dc7f10fda314a347cf831cf20cb402b932d1c9515fe13d91a50cc61aac3f687810afe1f447fc87f7187515fe8d286390afe1dc448a457f9f0e39f41968057265a393a08fc22109b6047c77e41ff803a18e43474101803a013c7b78f31004a198c38b863904424da44a78955234a0de4196815d1c6e131482d8e670082408a014c07300520adc331801d0e2e1bb431c8221077e0ed40808693129a254c4aa87110afe472c1bc81ff1e06274434491a300ba24841a3847d0cba158c7c1931d1d261bd497b80371c663af4093818089b716ac2d8873a820301cc00e82210c72024401493ab129e25344aa91a50e220de408080251d6e057470f84db04f609fc4e88e2689b7016c0128663003a1ae411080ed1c4e1a248d18921111211f41a3865d21a6158c3d78e4a8203088403993ab004a1bb4014895506f20404222c10513cd0ce64908e8682030adc1df83b501d604341528065056201044e88e588053198c00e87170c72013c1108f6f012238dc9d5895506f20094080802901d6043403280411ccd040645d80e91f3d00a615b83ad076a3d542188421020a278200ec04f003a3dbc7cb81231c6e00a419c8f93205a3cc411087f30fde040422293ab1f361d2c33384db098a3c1c0ae8697a4be0a9226dc74b1cb511160918e37044241a219cd02d1e62048c71b865904421fcc3f8875b06723c1c33e8634867304043f987ef008a0a94440871124aa4dd47cd401d84421fcc3f89015003a3ddc7e181230cb240b471f89210c6a3ce40148f0f0cc21a047e3821384fe05a6080804502d100763f987f10b461fb43f785b1003a1a0431a87090cb219743a98f7b1fb63f9410085250ab215246228c47105a3102100d3012011007600e902d1ef63f5c33180251ef608840718fdb20ca230475140e3a7ba4c1200ec44501c6084c79e820123260072109c2210fe61fb41098fd70246389429f8e470a36148c08089e28427088433187232756253c8d28213003b0884a3e853f003a0ce2222c2211ef63dfc7968659124203360668f0281c708840718201202219644908996840318f411086971e81038e80a82210fe616d41e085ab0b46253c8d282011e7a048c32c8e2b12423bc40148efd02ba1314333875f0fba038c3f24201929e469411082011fae048c723802912164c1486b4201929e469431e82210cc61c8c10082130cce131498c4213921603a486a42018e46198c3f985b50fe20f042d585a304021a1477886cb040f19740748fda840325343888207077e1fc41d685ab076a16c44e886892346017449086cb040211f413a8181030615ea103c2070ebe07fc78a4207a02a07fc34587e483ff09fc0764073809e08843f983bf0b6a1fc41e085ab076a168c3f687ef09ee3e3c7b990151f52081c0398fad0cb21b842a686cb12423bc479a86610d023c2c1568fb91f6209fc9d58bdf179e2534237871117ae1eac1094073840e08ec7b9804f1f1e40547d4863d04421fcc2da83c10b56168c35c84db1f6a01cc7d886ab0e2e198c064894f129a256c8d286c5065a38ec130876d128e1dc43c28fb917de07fc7784073809e3e3c80a8fa9040e3dcc31e82210fe61fbc34084450e2a1cbc3858f3504c20a5c71d8f0b00e60cb2222c2070fe21fcc0278f8f0d0218d40ff90151f52136c11d8f730c7a088434c894f234a0cb471d82611e6a11143348f0b13a2048413d8e6b01f64972222cfb51ee646947d4863d0b461fb42d885590a9211146228be90d763b0a26dc04f1f1e40547d48f730fe61fc432e90650c6a3a6c33088c0840f3dcc0278f8f202a3ea431e84f704421fb41038e3b0a7e3eb426d832d234a253c3748fb50cba24846178bbb1e161afc2aa46e98f021ba229fc7f30fda14fa103c033040e19740918fad09ee1ba67da8f730b461fb42d885590a92309c5df86c318891a563f987ed0e8e1b82333c7f30fda3b5a2a6c7f30fda196413186e888cf1c4c7bf43819fb6048c725432d805241aa08bd3d11fad013e11089350cce045c832832d244623044a69231009e39fc1c08eab1112485474343818cce119a196c1170cba41941108e93008e4eec4409231220a49bc7c34117926a199c846846504421fc42d187ed0fde16c42ac9001022e3e0c34a894d12a648c48f48c970a9a3a4c25a910124de36e4185832d1f0e158c7a89105070218a49794c978b62168c2ac8221192d045e08b8935a11a119411085a30b623ddc49a85591f96152464bc4b5183124d684682210fe21fb432e9065192e1e9c185832f1269314e32e9065065e325c3d34935992e3ddc74f854b126a) (ReplayFast.packedGroup 6 0x88407180cf1e7a3d2409191691c563ca408194f900d5033e1108109019e0a92071c68d003a197c1108021019a048c0008ea322d245d47b040cf84420122066c01d0cbe088400f8e1b22ea0102027c879026100b625b8640804b1ae4281801d202639d432f87f30b6a0f042d585a3004a00b432084fd0d3a0c8425b80291de247d2020ce3f1c4e393c8198e2e805b140c00e9013005a4054340876c805b0074809869b0a06088425b8c16804b140c00e834b0476404c016802504da013c06684b7008103362d585b10cee19e433e8577019a033c0718f3100e63d22071c04520e5033e2d585b10aee3c1c6218df2819b16ac2d885771f363fb4039c5651895013e399871b1e7219dc7a040258a06007473a830b2026190427e83210052013c38d8073096e1a0401240738cee19e433e8fed1eca260c78c404f803a140c27e83210052190401690130cbe1a7c3f985b5078216ac2d184b712423bc486d8fce8083088460f402d8e5a30e2014c01d0cbe00ec2d185b125610096396871b1f8d007600e8503005a405401284b926010096014802d202a00741108041004a1cb431c804f1e5a3c0c02281010f5a09ec2258f7e809f00740148221005a405402080250e5a39748d2894f0aaa265c77e40259eee3ce478780250c86134c084869708910106014802d202a007411080411eee3c3c012864309a601142248917111601940169015003a140c27b80f9020639bc82d8e3e808300a400e850309ee08843f987ef0e5a18e40208f030aaa04044a6827b0e22013c26c8e330d52416c3148e6308d6119a020c2210052007439694111cb900a60169015003a140c27b82210fe61fc402780291ef63f0c01284d50c7a390c0398fd70d0218d432e8fdb00823c543348045016a3cf482d8e7301f2089a05ac66902121ce4845404180521fc43f9802d00e63f5c34086350cba3f6c7bd8025003a088402e92a902423cf4739810900824d9a039c0291ef6007401690151f861c8433180731e2a081c4904073805200740278f7b09aa390c01690151f8618f4012850309ee0884022946f0f5a39cc82d8f3c8053013c0169015003a140c27b82210fe2048c32c854d0cce14fc36589210d0200a426a8e3f1c8e38ac713863d08d900a601686591242007428184f70a9a40541108f7700520334796404f805a405400e85030972007428184f704423052016c01d0a0613dc02782211ede00b425980731f2e048ca248e3680e7013c7b7802d003a140c25984f70442134c60a402d809e3dbc012801d04421fcc3f8865300e63e5c32184d3089224444ae80b5047600b438d9384816b013c7b7801d00e63e5c26980250442190c224890d0e22194c3f987f10a9e18d433c867d01c63e8c7838f9f26be0cbc7aa4073809e40547b78653003a140c27b82210fe61fc43f781230cce1a5471b87591f3613547d286350cf21a746de8fa2805b252c7cd40298fe61fc47bd8f7f0cb21a0431a401d805201cc00e804f04421fcc3f8802d1ede3e4c3218653016a033c35d8e971f3e072c486863501c7198433b86791f363e8c3558771128d02d6027907f0ca608843f987f10c6a02467aa83b5077619e433e8fa321be3c1a016c091005240547bb8073003a00943219015044202d478780450ad607cc4418fcb234a1974832832d005a1aa480340b5a02a08844e88921052a19747378fcb008207ca048d015005202d47e38f77004a01cc00e864304420efc1da8f39012238fc01980e313a21a248d1805d12420ac40c0847d068e1974086927d023a158c0c18fcb03823b1c021816d10ee0e72071cf391f8e3c3c337827f22a502d601490151eee01cc00e87f30fe2168c3f687ef0b621a0431a87090cba1d4c7e585591fa615243fb8c44805301cc00e804f04421fcc1d683b50fda1fbc31c8029016a3dbc7bf90510d02047c38a875304021c4c7c5852504f63034080843309b63c0a05ac0290d1a01cc00e804f044202d47cd80e301d21aec7cf85a30fda16c425a85590a9237246e387f70ea63e92074c04f1f361a3411083ad076a3d5425a8c1f0eae1d4c798843321fe3e92071c025003a18e402782210fe61fbc38a872f1e622c7c783900d008a038c7aa889f1f4619fc385827b22a5038e02782210d76038c7cf40b5804a00a4039801d0c7208843f687ef01da1aec0ae8fe901d21c54395872f1fe63d0421788670bfe02d2074c1ff1e3219a407441ffa3460d947f6866501d105763f987ef0d021c4c384811f04f61c5426d822102021a2c77e4101808a25c2076c02900e6007431c82210fe61fc42d185b101da047c7b2815d0c6a19742ac82211eca00943f887f30c72057431a865d1fd202d42ff85490fda1fbc08087150e563fcc0718c450cd21afc78c8867177e0b544e8415d8d121a1478c90591fd9040611087f30fe2040432e90650c6a3a9c33091cc823f1fcc3f786811e7504063488fe881db00a4039801d04421fcc3f880ed0cc218d432e811f0e5e040434c411f804a3a2c41f40ed803a088407691a5129e4c52076c01d0c720884076872f0d2604064aa837904424ba2076c7f30fe23d04340839d0c6a19747a2402980e6007431c82210e2e198c014810101da3cb4012811f0d2646944aa837901d2242c2b583391e8903b6039802901da0404331801d0e2e047c8d281ff003a)) (q (ReplayFast.packedGroup 6 0x11b623687e108da3ff40028ef900461fcc3f8864f0c6a3ac433e8fa519323c92236c7f30fe219e4017863488d700140798ef888cf194431a4465876a0eec3d490de889719e401786a6814f026c053444981464c42219c0d929ad10ae11682d70561108e2fd8020870b17d440f438190ae48121b2c2c3080648821b1c5e90a010ce6054826e865b20b449e432b90ae06b216ac8610d4a1f92169c7f908710b3e20191b2854b1afc2b9429d89a20e5442b949e852b102416e843084db0f7ca0b42618d8215ca113c8611dc9084e1df82128043036401042219e9a521a10fc2e107ba426a109c00504e1081e42b846883ff0f7c21841f781b24f920f9c40d1096524a0e5c83b102506a636a945e83071e7442b832283031e8c325416d86461d8440641698daa531208fc5e107da517c4a1811e82bb0fac36b880682430fac8ea411f8dae0a7208ec3091d41045e42d86d7292104261f681be82071064a6941018bbe528a07cc66d0d7a263c49384dc81db0e540cb40e988321dca071c3cd27ed033e1e99151087503362059472819303fc07a9004816b03fc082901a810703fc80140738f4e1f9a035c2e725ad01962ea861480a342bc24c90a2809b1f240604049882a534a020c59d228500b61ee932a804b123c252849b21c9008620a81d4803b18a431786e4801b0f5c35f85c10ff9002e2e98e68800b16c42d587f10fe6088400e834b0cbe39d4809830b004200340208f59000a150c4a2832109fa3cd48468fa900161a2493586871f1e3ec44658fb90aee1c8c039400b8fe616d41e085ab0b463c2c0058ef113063ee2005cf0b1f1e01449b0898b1f7219fc7d84005801a008400e9013044200147d490150cf219f40054005801a008400e9013044200147d886810d0619fc005cf8f00a224dc7dc4005804200340208f59004a1a3400e90130cc239d4185865f069608843f687ef0dda001479a808312a647a48e583850b1e107421185ff1f7e219c3d1926906410016010800d004a419474d801d1cea0c2c1108625001638ec7d680c9129e225c0d48004804b0034010801d202619841108fb527b600840068221003a404c73a830b1f6a18ec0128fb10d1a253c93f878f0ee23ee434286871f1e3c2c310802d1e69010600e83931ce9009634086830cfe3e3c02880251f71003600e8e75001a0cbc4af400d803a39d41c9801d2026198473a830b069608841df83ad0082251419084ad0a3a13b4275851b04ea00347ae8e3f003e0124787856b22a6221c13d91e9121e0bc2024c6870fc50036110801d202601047ff8945095a129c19084ed09d6146c1a583bf075a09d400686611cea0c2c3f687ef0fce219c20e838511e647a41bc89530dea4f6c98a8380801b3d547178f61003e1f8c330867f0d0e3d9477f80c9001a10ac75c4041803a39d41d683bb248500a67cd85651fd900963b8932925021e3a010c025003a197c024804122ea00a4010901504da002c7e14021803a404c33082211f2e3e4c74b8123001619dc33e80211c6e3cc47cd82131e0d00a600e865f008245d473a832f0092009428190130cc20d2c11d82210fe61fc40148f971f3e3a5c091800b0c76008471b80ed1e621ce405a85571e0e25444aa926b11be0de47cd82cf2a0e12a413d8e671d820d8c10f40298082140c00e8029003a197c490804d09463bf2026c01d20261a043e68e750cbe248407685ab0b461fcc2da83c11de201041978049004a140c3308221008a038c032837912aa122a020c04d009200741a5823b2026197c11087f30fe203b4020867d0d1249ac7c98f311eaa3e6c3e682d32405010602680ed009200741a5823b202601041368f931e623c1c33b8045116a3e6a020c04d01da0124012801d20261984110806b0246010471b8f311eaa3c1c00f873902d201148b4827f1f4619fc7cd40418d1a03b4012801d202619841a5823b0cbe00ec11087f30b6a0f042d585a31de21a043e68041019a033c7948f6504263bfa067c0cf1dfa41a430040cf808a45a47a488db1fd901ae00e834b0476404c7cb8f3d1ec23c543408491008a236c7eb404d8092009400e865f0fe616d41e085ab0b46002c7cb8f61202a24847788fc309222322024c0250a060074809846500921904312800b1c8601347668fd6809b19dc25b402989fa00a4190404988ca140c00e90130cbe1fcc3f880490cfa49ac25b801d0696140c8ee9269044201343e68c1e809b00947e18fc702463b3471f404980921c54012822101da013439c872900d63f5c78c812301d2007c0fb406b803a404c33082210fde19dc7e18f0f024638fc00f92e502d10136076804700921c54012801d202608843f78f3d1dfa048c715801f00d63ce43e6806511021c44026870e80d719dc0674049804a0074809804900d63cf479c81230cee38ac067cecd1e8101ae110801d2026012423280250a0619841a587ef00d619dc33f8fc31e1e048c0668e3f02d209ec38786d9096e4772035c0cf004a007432f834b04421fcc3f893d11fae3f1c2a391dd0db2307a024c06b004a088402380cf009203b4032801f01d2048c08b8f3c81db009408481031e7a048c71540e99c564f4472340cf804a3c5478c81231d9a389a035c68d004a007480982210cfe011c0358f151dfa048c08480cd065501ae00e868d008e404c33f8465004a) (q (ReplayFast.packedGroup 6 0xfec14546d9879e3a72367c5ed1fc51b2e2fe8faa8d8b0e4c78f4135908e04d235dc8411d7d0ace206884b05651aa645c92a2883f211420f433987d20ce234ec52725111a6617b8f1a86370dfc17b831a8d2f1e748bb43658bd20d920b6c3ed0bc205b234ac5410ea91a4e1c68e908d2338c4a43468f905a0a1a345c6bd0f811a0e42482b28ce71484325466f8bea52ca336c5f7286119ae42f8280839717040e546698bd2205a084c5e10211199e41585008cc70bdc16746618a4e1baa32fc52725290e7e4c7899311a621fc72b839f085103e621f80f88cbb451c91b464b8ba24942321c15911fd020e07a80828c8320ac89c463f8b9e51722b0c17f0ac118f642a92608c771e6c8aa46398bf23b2a312c5190c3118863db87b10f4a46d230fc6c90c3e20942ce85a9234e0ea435b461f874a0ec48d385a10d6d180604e80af0035164633d93ac8aff31444fe8a030d7a281205cc015001e02e20c0c18123ba25d226ec015001e13722b5c9c70f4d155e3f485c711ed15562fb83488a9f1054985454d882a03640e740e98bfa03a2259c4150965151e15c92368a7f212425444fd8be613de42a861489bb17dc49280d503a1136e1ef85d509ae450c26cc96106a60d6226ac3930321134e2fa8851081a208a259c5f726160cd40e9441f8bea174c411841f104912a62ea948484d7149c30c425b84b609ac1e144a3894620ac4198c108947316c41c8c12893f303c62c882f18ad12762fa870e89330754249c3a5037911ae1f58de31e5e469c217c6cf0c69107e33f8591234d0a0e3dd82828747015c23b43899d7e46d41d383a5241e208437f87a4869b17cc84143498ba2148430b429fa5c6231a144c17102f6029a121c03509ea118c120c65b1019085635780790985041623c862f098502462fc87b9103d02161c491ee808f19943318fec8053057c014404389d6182a015c02b008631b435e8c7280871b0c35f8d228057349463a86c11a7500a60218029005604143b38005008e305c24d848f1db6107c76f40478ece1f5422580470ca2107c353867d182e02142478f54810b123c7cf831520e1011e2d887670faa168c2ac800507760eb419e844b010a011c1888f82808f008c1da87ed07760c5444c910117d222f454291db073a160c7c38beb12c61c948d18f028053010c0158105042a1f5400283bf075a168c2d880290ca219342ac8271008e3d141008f2d0a92126c68e40478b62168c2ac80050fda02140238ef31db6126c88040858b62168c2ac87ed1ece090c8804047808e09047bd8fd51fb5011e5dc8bb5062a126c7c140298fe21fcc3a687cf0fda3ac431a867d0d360a24109804704260efc1da867d055a1a6c2d885ab0aee1fbc04290190a2a07e45e48bb3178a2f043788028810b1a6c33e83bf076a0ab43f78bcf0122370c0424289877e0ed43a682ad0faa00143f78a8518463d947778fe906923dfa121c49b1ea1085600283ad07761f5419e4201800a3ca476a83151e89011e326804683f300141218ed51c56091c79e40478eb21b8a021c1051eba00ac1da83bb00863c3c60b896d008e3f3c1b9834f17f1011e78780051dce008c7ae91bf1d8e0d343e483a31f95010e60b804712da010c24d8f76808724847ae8ec70086001477380230cb63f2c44c88bd06f2018424e8492808f011c8df8921182e126c7bb865b0fc5011e0028ee700463d747c9804712da019c441888123ae48c444c8fcb0f924ca47e7410580560a7c24c815f000a3b9c3f687ef0046041479c842f0ed6219c3eb87d10bfe3f2c7e7864904fe3e4c1008fc70cd6305c24d8f77093a11ac787804500c2220c44091d70e2207e410a823b04f60a24177810f1cdd11ae2d585b108d5127607a80ff1cde38fc24e834484ff011c24793ce820b09fc3e88fcf26023e4c0028ee700460414289427f9e1e1f5c3e88fcb1f9e1dc4339849f000a3b9c3248f0f008a0adc1df83b5055a3f1c13f9255179e230c24d91d7122a3ddc9d786ab1c7e37047e1449f8402031c7c9449d8c524e0a24ccc17053e1294249c4a11f511246002863f0c763bca235d3b308d5122e3eb855c88db1f442bd446b8af60b42233c49f182d090e002846704863baa233c241047e390a109c005077e0eb41378dc1042511962498c1686a701d40188334853f1f6c01542438486388a126c023053d021600283bf075a09c42d885ab0aee3d040148085091e326a047cdf719e61bc46f94085800a3bbc1208fd6805700ac0638fa4805702147fe85ab076a0eec2d8808f1f1600ac767857b0ad20b44792837b06a6126c6a8402b811e02147fe802b12723f4a015cf8b00561994460818b1d5d023e047867b1fa61294042808f0d1219ec2328f24811f02147fe80051df216ac2d8808f1fa618fc1269267129a1c442338ecf0af64bd41688f2488cf0214047824d005611948f58f2488cb001477c8ffd1fa618fc933802312aa0de42b5424d811e12947e9408f8fe61fc42334085982e02147e986850fe61fc431a865109363e2a042d1bf1d9e001477c8023094a010c033837912aa18fc04793011e4900ae0028ef91ed611b47e9863f005611ac7d291bf1d9e12940218085049a3c92015c0051df211b47e9802b260203cc7d2402b88da3ff43ef8fd31ed6001477c8f2526be1194461849d23ae3e2c01593fb1d5d) (ReplayFast.packedGroup 6 0x12d2731c039031d397e01c81569b8f29842848a5093bb371c4ee4e5d8f4e1f8a72dc62908c5396635184629caf1acc727c07d0985392e16582bf16a9208e31588231c93018c4124561a2e24c042b04e478b3e5112722c6b70c690c961db83249c873a6473a84b49c7f14442858dce86631f7419887e49c770fe4201917e9c6f1a7c351863483af10540eb47b39cea511c2ac442f8f6610ba3c6c5370f261e3422a873e82774c0409d918a9c4705f47114d119b16360c21d8d109c3f0ec450692789b93262421d8d8e8e831d046e48e1f1c6307744d94e1f9c6e37266e487411f89071e29b85d7038d1d063a08c511c3e38c470f8e379b92273270fc74118a2387a719c01b027a1f447124e3183c628f2711c17300351f7e3ef8baf106e2ec23efc82d10622eb23a0ce23072a38bc71187411b921f7c04e8e249c5f05cc0a181908fbf1d0462787df02861684712822f204138ae93c83c29c4f215ca264e25a96e006a711cdc91c3e28f40f189cc9c3f07840f58dc916e5386e70d8a73106e29c270dc82d106229ba6e4c2a91b87370c4f34dc786fe277a6e1c1eb180d19761b182c1078e0dfc32e4dbd83ce36e60f58ae69aa307a451e453381e209143a3862d0a6511ce34f84728e93216408f416d82da0c8c3a38749110104de7978136821317840a5879d072641d47f381089a77210479780c1039a34963d886fc885f1b74217486d882a08b41f48c530082247c442892510da0752020c16f0286010268ec8612925041e083899a994b18b49524c9b8ba2183428c88c299331f8422587e6992f3944a504c75874a22e2636c91f0b4e050c9e6444f889e13ea62dcf271ab9314e1f48f2a98a30e548fd497ba57e25ea624c39507be3aec6528bca988f20b428586bd06c922a61b18875a31210ea313c8750c4d097e454843a84ab095412f83c2975318c4319870d8e1a1c1a3ffc6bd0d7e32823a0c149015e313a286c3f907ee2ea2259c5d509650e6e2e387890ffd0e5e37886bd0a1a0b0c824874107360e5c8ac4c458ba214649d84c438dde21bc9774c3f910a3912113c2dd044d308e206884b28e5071617e81c486cf212c1b34c0d8ba621541534bef882a479c2a7481d925245b440e48cf8d7e233a5f4c84b2409045e2f08116979f4c0c3b192949783217c15341ad8cfe4d4c0d6447388e612d25dac3cd10720b048244b1f889e5362542c5d7014e115c9e141298d0a04a24f1c3eb02b6116c7c0865b100d274632d845a932f0fac90d412988fa482c02b8128931714f40d6879d07261e944c1c7bd0fc11b463aa86d10d921e363de878c92e31abc8d3461f8df6187a31cc1790c7106fe1f480a9037d25b60bd80b1813e02c400d44f9889a14745fa84f892c706ec1d294d292bf0dfc067495da492154249bc1bb25460e9c1d280a3012e24da48bc1010156177c5768143122d256e0a582ff290211240be818e8f5f1ebca6a81490286249a4a9c2290ee125461f492dc8f5f05e4a6994d50f5e0ebc1d280d522863de422444d582f2052c26a494d927a0ae4791494b8dfe02424a1c17102f6112249bc91d124e24940e74493924e124a49acbf10ff9245e0de83a5124e073c24c8175122e2492493c0d520f905060a681bb15da4a8c1d3809f123a249400d83a50282073a48fc415110a073a0c2c0d50309245e2d48876922b0fb42f08243021200e406f84630cae1d1a1b3c0cd06cd244617391ae921f4c9c8c794a706a64f92486d4a52529242e431806491ef218c95d48f38ba6217430a46cba7ca04ec36548dfa9522114a5248dba372006c22b855a84172bb410548cb8f2215d2464c03522c1230e01485b8917b11d423b8629001e117a426c84d095112ce1f488a5013a450c05784b289ef174c27b48bb8a5a4a5a45ad2cf0af21ef41a2489f82f24b3c3e881949133149c97c489790ba174c153488b8a4a222642c8618910f175430946d78ba246f220fc6bd1f39104e209841e8d9b33dc0628b9883af22140eb46058dae210ca2f45398bae1e6c5fa85590c0a14e4366863491030fb42f08ef690f3015c8f8480d8ba6203243bc44927d601fa41fc143089120862758f80903b0f248f048138bd217ac5d1480587da3f42401c6b91052517a3fcc23300fd1fde01b8e988fbf0fa40de47cd85ee44ba3e0c3af23051eee97094ad003a517a3bfc8490709127e251849e8ce70e9c401877e8417174430985a9041602ac9fe86728f5f06dc0dc83a50b3a074a3d6c5dd10091e3e29286188ee3100c8ad476d8a3a046a3b5c5d525a11d962fb91ab0eca1baa0b2c3e502c91d861d985ad104919ae2f9866a8ebf173c2fb91ab0ed6184a3acc51925291b968d18c3e86db21549f7436986da0da41e140418082074a324c8410dcd14ce31986e4847319240118533062a08e23aac5d90f36214c8da86d10d9220243ee83a70d36496431a4753805e3a123a6c6c310391d1e1f68ff0892707440e7859d09251cee0d19423232d188609981b087132104310879b07111c96108918c84b7001412d40cd87b60332369c1a10da50d8e41883628c3f210c30f4561871a158231dc5d90c751c4e1ee8e7089d317c48d840b780ae02da141c8490505085627482148e23001476d470b800a3a0a37ac0051de9003641b800c847b091c11e43a187f60e82374c2bd123d1a1e3438e488517)))) (q (q (ReplayFast.packedGroup 6 0x30d45318a2f13fe092619691890d1d072e7b88a571eda27f451682290d1e26648cf89890492248c0e544d589aa26ca73bc1eb03d21ed6a0d89b28f471ed474a430187261e8c36292010fce1f841808e76815f052ca4080af013a24940c64f2994d60a1c5184eb58062044a71cc3cf0802092a03dc1a10fde106406081cd27ca01ec993435d8be2058c3d5835c89f717343f483cf011a13ec49e89871322086443e946a9c5b102c2198e2d1d75236e2eb88da9c5b0ea47944e2985122fb405344fb8d860234714893c89f34b147cb431f88761e2409c831e861f05c475a430d889a487c25e84fb1c7213e2125c2290d7e1fa4125830d047a3e6a125c7e928ea0c3c716824a82630e9c0984fc58026003c0c44f37821e4f9203dc07b1e6d3d2625084a51e913f0e01c845e9f7f06bc44887a69f7300448e04fb5a75a12da39ac0a50e690c867c083209daf3b5c2dc4fb182f605c4a114fad85c20e0217fd4d505fe249a027c9250b3e16740e981d1075e035402789269f5703c4a0a4f2f871a088a238d14d08e12fee797847888e302fc8dc847097db0c0c0a393a48e0b2fb417b8bfa87230e44195c3e10e0a1e741954fa9a9b2016c2584fa5871a4d427d1c3d529153e6e15e94769e3b223c15a46718a3a19c22eec5dd1e393e5e166947109fd3e3e28e811491cf21043c8920e872f0f241cb48b5916a5352401c2290572239c47188d3120a093c40185468e4b0b5c11687249e6b0b5c1168f34892702a4493849302ea18027c5c14903713e1e04c8e23032924261fc89089f070bdc1bf8f1a9eff05e40ca442f87d610ba7bdc6f1058243427bcd2a3029a250e4a181909e6b10cc79a4425884e109484f498381025202217c983085d3dd61c9916480c721041f581a100c53dce4558e6c9edf0e344a18194828b05140a7801a9ed717cc4854f678ba6217430b4f65826643327afc82912dd1be636186f912793d764f9893c8df31be44c74397872e518a483c6f104410e5e483854681df172c35e839701de164a4e3c5f7138d3d662e7855c9eab508c1394f51875208cc3e14f459e8a11d27a7c44903793d3616b918086430c8413b4f49893643c236ec6dd10193d1e1a281189e8b0e8c797c68126020aba6f2c4b90cf612c269dc64d0dc218bc4fd43438dee0edc1a14cef90925302590c7b90efd110e2e58442925b33b4677800d18c10dae4188de4835b08cc00d40639a76106406081cd264e06b4031836b125924464de8831137121a65bc883716f5210e1ed8468903f2c8c4168b20865721a419542e385c6244237fc2c1057e29ba278c4f12125187e1608ab482bb3f7c55341378c3e210c090815d0b3a3cbc09b8791103e1bfc31a4f3b97e2381279cd15f15e13cd620a8f289e472624791420787c2081a795cf2b1a093cc68a58f249e5b0a1c6664f2b9e1a33f2794c0d91c321532792c28715b13c8e6cb893d190d3c861438d429e3f179c6fb4f1d90ae398278cc6c11b613c56297912a9e27275c41889d29e1f2d143618bac9e1732c435e8cae9e0f42445224f0381a6035c00d48359e0620d441e8bae9e072de44188b7c9dff2aa449e8ade9df726241964ef9964a20c459049bb937a20b44dd4ef78d82418277ac6c31c1d3bce0f089bc9de314245864eef9bce20dc6f4491192220ec4826833987be02a419c8f5f189d25f6114897c9dd7100c3f58f4695ff3edc7868afe9dcf29cc49e8a069dcb2eb449e8b449dbf0f641e98a789db745340894eab8d7a1b045a34ea18d7a1b0463f4869875e21a2749ceab0aed022e044808b156138fe4158f4e99c33a845324601a4f2180264dc82919350e5e4158396903b20e440e44f98bae13e2221c839088513c667080eb09e11cce3998e929b8f38fc6e34137908204da192c3e30649262e429898a86cb20c41b24e87878e3a1a73cc3f71cf1252e423894a98470f6c611423d8fd208f21cfc3c9073d0d4641c8350853f173c14f4b5987ea0fe41fb8b588c4f1d044fe44438d7a3bea220c4430882189a76bc22f0462130a368c6d12369151e1e48546929b0f344a64ed599861af46624ecf94c228443788a6499c3321c15d82c919c13b363788d949d9736241648c849d873b0c6cb4ec7a0c63392761cd811302321a760ca510d8627fa633c53d0f4218d211bc4c1046d13c616584f1058a319a75ecf751d0e4b2a75cc501146d38ae94d8e2a8543477415082709d6f385494343438caa0d0a21bc3dd086e09ba746c64d1d193ac62ce931a9d5f08bc03f4eaba49e15e257dcafb0b0e2c5a753c0c519f13a865ce80c519f5201e750857a886f0ec421b477d87861df494d857a885f201c21787e09d47065c06f84b49bcb20b46f24ea1927215da74fc62928113a763f1862d1d3718c43534e99a1723a4c8918723224d3a4e38e872f224922fe0d188be8def1bdc1394073a67a01ca748c4b7096200bc2314e8f9c6e12da27ac4b51c8613d4138427584ea1964137477d8b621df41e14e8b818a3a2a300c01b0c0201fa745c6f117393a1e1e983d115e13a168758d989d0720ec6fd41d78bf605e40eb4e6f9cde2dca73fc2c113d939f635b87969cf30fe41f98b6e9ce30afc67b43658a220d924b8c971242539be0628cd89cd715ec2bb817d20151e3678987bd0f1925164a28272916b05e42fd88b49cd31e9c3ee4e6788a6) (q (ReplayFast.packedGroup 6 0xdac5f2842f83ba2a6a1b5c1c703c20774200819d071e0f6c3a082b306d652bc0a594811c3602042178a7114de280c3f58250885f078470d8741098a15fc2f58509085e1be44ec442f940a15cc539436b922226e44d48efb137909461148250838f2e641c7836b0e9a0f6c0e382e1086210345f2882914ea10bc577841e885f10bc5cd436b885e0e3c0e38be507b60acc3ef836b1062164c1fd84030d262dba418cb45168e2d241ec86278bd238fa2c9c19b0fbe16fc114808d07aa164c7728bad13221fa4310c87d0c4209422c9cefb0df22ec20e3c741038e0acc47885931e2620c40f38a8a8b2723c4284836b03ce446c4e0826113ad071e3a085bf295e520431380810566071c5d68bb113aa3aac2c9425184a224f240fca731dce1fa4128c3d70d8609423daca8b03ce275a3b6c74112851d364bd87408c4f20a41c794af130a1f7a2eec9a514ee2604544436b94ee2a2c54384031df5071e0e389c10df2274a0e3c981168a311c5a441838212395c0c181dd03c2071c1b585dd00d626c22eed4810e9a250a1b5c1e103ba01ac3da41c783c207741c781c71052523421c840d0bba20dc1b582e107211776a0d85dd103d071e0f081dd0566071c54c838f295e2f9431341c783ba0e3ca0d8983038e2954170876d182e161c54e4a55a83610bc0e38b1503ba319c5864983a8360784718462794aa295c4d8862713061be21b5c36b1ddd20de52a883114b1207e77c8837103d319e5878b11120e2ac25f2c14b2902025c0518e23031925ee170843892970aec95c41838212395c027818312962cba217c38f10ae1e742178390929701aca0d838f0566071c2ee87df12f60b8405694290eda1ae460b89cb1732252c7ce8aef930e452c1b18b3c92f7177415987df12f5272e2c38ba092f71774159863517362e742018669133226245cc800d1681060e3a082b312f6272c59f8b9103ce29f40c18943171e3db45c6497ba83620f24a5c587150123c65f289d290d327540f38a88907b29fc0f389cc8c6b18d45ce476d832e14743b6811910770d4c0ca46f984520af44bd800c8c6b1bc45cc4109821230d2128c987131e086446982f511e20942084c6350212395c027898b0a7a20f4963883d1076078c4c58fa712b61d040f5948113aa270404086f8907b14f44c58e8516e63e444c5895b0e823b0a41dcd8103c62e1a41ad17b1d251d3605487408c6b18d402781dd03c6055457346fb818a298a31ac04f02aa152e7cc8b728a7b14f442387b91296024437d8c670c6a1a843ee41678b82170c54441658b8616f45404109809e04240b381651b4a078c5d241658e9a0594414879d0646078c0ee8aee82cb0e4c414883502ca152a3a6ce831b29152e434883b1759059e41e8d91106e20f40b38d97072620c441e88290f3a3f4419181dd15e5059e1c9882910d220d40b2c79d02cd0426084804f172a078c6c84109809e04246ca81e3173105560b28fd28213395c02781550a96078c084874d12b63e623a6c74d058217fc3a082ef0a5e1b9c85d81eb0afd042616081091f311d362848b8682130e4c3ce8fd10e1e17fc4ad810905de03942978dc7217a40ec7458ece8a97078c7e981e902ca29fa0aac04f16e63dc40f08fdb02aa256c7c841558e8226b44fc8a3b0afe291417784f10dce0554a40814b0a12412c51f80810a961d327edc1dd295e2b9a7eacfcd0fc53dc60278f7116e53f4ea0d89ac9ee307840ee8f711479241e35f83d7120d3f4642081669caf331c715c04f169e07745608d1d872640e24a1c3db0726052c68e8c4f075e0c5a136c14b1286520212ad16b0b46052c0cf838f07b6101c17e826d04aa504a504caa7058e2b1a4d1c2871411178e993816f0bfa106450693e50fde06841b3884b243a0e540cc91f71eae395c2f189a29c2f068462983e90082458c5068e171c3e38ac0db83c30e0e09143168135035d3f264928194809f013c5f34fc782524efc38345b7828a3ef2057c1e7160d013e02780af0b6e102c8a482e1055222cc61a858118653e5e1548c349eeb100c5778aab15ca20c477dc2bd1df539367268d908b6f16dc7ba8e4d8b02363a2dbc2ff1b2102be02780af1c9a079c1548c350b0216dc4f44e4d809e02bc46ec1e7147902be05783e5055224042dbc38f22c90f961c79038815f2b9c0a585b70b3a0f941c980af11ba0ebc7264ec39d8628f27b8c16515cd3db635f83649e4b0d8c5864951879a4122027c04f17cd124e4a8837118a6050c2d08492923b0354068891d23722a144934efb8bd21bc4360947e9de33bec4cc4e95828a065a73bcef115f933061608aa093fb17a4588461f8572187a491c2b905823302227c51d01aa249c053844e92032c242c08b068f633c9458441cb845e4e32027c04f03951c360f48b10809f013c0f48a9a809f45aca4080a3012e013a17fc2ff029e18ce0bc818e89ab144458644979c2a4a7a0e5c1cb03d6288ca578fae839707ac50881eb0396288c0f481eb072602bc4d941cb83d6072c51140e9a64e05bc9f281030bfa1fbc0d085df028203a403e85b90a8218b431886330f6204d438641cb83d610741c981cb1f5e506ca40916b1472167445c94810102506c1d78419092e29cc5038fc914b21e0448041cb872607a40f58e7709aa30d47d7814b290245ac040859d22c6072c8b5859d22c6) (ReplayFast.packedGroup 6 0x7ac6c741878262088c52d416d82620f540208223009230d4057816d1efa37c41748d2907a606340c381eb065a363c1138d5b050e26644c487fd1d8a2fc2196c041184d0ba6111813107aa02bc0b68dee830f088c09883d5008202bc0b68df1009230d45008a5314d20cb44c3914b031a3ca20b6c041082a06843f694a70bc23c141f681430f8608cc1e1877702da14ca098c2230e8e04c44d282e90b0230d41ea94d529a60e943df859f030e0aa471d804f0bd24b3c3d488151332262421d8a6303d6365a174c3d5044604c440294d5135106360bb838d100605240c641bd871a3c02098c22307aa02bc2ef804113525354a698ed3074a06f4058805729a60e940bc82a91efe15f4a2b87d305d22f347a190c920ce03cc85b404195da01040b78c3f1249010620a891f03a6050c02085a702611d1e11189a905521d1c6094803a2c605dc636474783d62992111c3d50f5e200c6558deb07aa1d1c4018905044621dc0278917079e25946f889351166261a49ac403126a3bec1968e0500d6368249acf7d1b063764035800d126925963a388030332363a482c87719e1200e3a383d510ee013c3d7874d122e160440189051bee20f421d8987229614046c8806b1be520f66d3883d1bbd24163d781991b211d1e1ea89651956088c43b804f122e1ebc3a38d6719fa37541bf8905129a38023a3c22310ee013c48b8bd50e8e356c15c83c706fe21a4704894d1bb51d1e43b8223009e529c8c7813301021d1c6ad4965977a0f541118877009e1ebc2c08803120a357415c8f271be9241643b8223009e1ebca53918f026602043a38d5c900721dc3d78cf28e8f08a415c83c706fe200c2a3831b120a1e048cf89650e8d1046778828686070c6c666422390ee458c0c28411071a167411183a706063d3a4dcc3c7058e33ec4348ccc90ef00842a680d90b3a16a40ba816f089221dc7c5801a936b0b1c53349b1855236624d6c199161d26ae0cc8a62934b01244d4495b815e2b42484c22907f613ea459d14b050e356a44ec2b910d30dfc484483d9a0a32ec201806b1df6382a3e0c0af1a551e761e78abf15ca2b5c15c837f246d1dc608189a880f70fbc423807a8c0726ac0f58acc87ab0f5461982a9135110be0bb819487cb14046fd43d5953607a460341af86fe151a08ec1af02390c5e6a18d9104f33bac4f5422585722a32084c3c722e62c440848155134221fc214837f152505567928ac08213330450440af8c060c2c0578155009e15340ba8393021212fc74a4109815e0554185804f021210542a680d905be05bc0ba8433044a053c0d64225882a153406c82df072610cc18b41098bfe02bc0aa830b009e08941c9854d02de05d401085ab086603640fb841529a606840848867032e053c0a2823304f21f848ab8687113908961c9854d02ea00842ce843301b207dc730879d20ea214c00e91c31caa08943e0438f955a07a464141559a3a055219bcbad0a122e3a0aac1550212152a195cfc5229a471405f429596f607a454440af9a3a22cc057426d829e065a057c109061626b4027841529a630d42c080af147e07a44da41c5838a26f40f48a46838b079c0f58af2820f041c143410987b60c2c1c7826d0212102c02794d32292519414a81c5184622cc195916b0b3a0cdc6d5432b986a0cac1ea8b0d03ce29821eacc35001a261c8a585811e52079c58b828715b50e461438a2e8657160455981e71401042619588b300d6308c1859465021238ac136815507222ce42f3800d130e452c3338b3c872316045a1432b87ca055441e426d87ca0c2c136804f28ca066458781e714c509b6611838f02aa0c2c1369465072201ac4598e2b02122d1c5d68a891762272c2f38229057a0f542018efb0a021bc460b8771171e26640cb851d0186228409994bc84db0e3c195886884932adc0f38a0482ab34740f181dd15ce308c4d8835f038210bc0aa89a503c626e44dd826d12b627646448d831b4235141248d9a93b326c421789bb12b6078c4e0c5811b2126ee0f181e1147926e61af81e303c2291c6d1895b0b0236a24d8c1e303ba10bc57349a98b0230d2217c3e5085d2696a57839103c63e424c5cee51719261665c87ff1975260e76a8ca884db0e1c136497b973e16045d249439c6e1f8a488c581172523c601a93bc906f468c112867d096d20c60298e34905b089415743179c320ea470c831702251e561798956876f1e541db433781b6037474a4279866e09e240fc7e3038e118a3efcd8d050e35023daceff15ad12fe11980d3097e026c03f476d8a3a046408d80d7014d1d362f48f1e876f1e841db86fd018118b682e8567222118868e493ac8b27118c25843b78f421e543e48592835b06b44ab4317876e0c5a1b5d3b506d60aba2eec9df050e27c22c9c6fd0e0d0dae155899512d21a0411a425180b63f1a0e3c62d0c521f1a0c1cb9f001a2d0a084c14b0212013c5ca81dd07ca2c220a5c1091cae013c0c181c706d601ac0f081dd1c261d044c5814b128626ea0a5c1dd03c226cc4c5814b290202041ed838f1c2607740f087410b261fac200819d0bba09444ff45dd83c2298a2c9c401033a3bcc503814b290208a4040881e86d701ac709838f0b7e0f6c72b804f0e82262c3b688690f6a1fa4201882d0bba066c0f383d913823e14114808d0c4226420e3c38f038e))) (q (ReplayFast.packedGroup 6 0x7a41f983cd0fea2b4c55c8b0516463bdc1bf82c727e90616a6a80d501a246e43194109826203a40c281af031a08ac174810907aa0e841ab84031df6108c0358d4b0da2351a084c1e902110ba60d78c7f06ce31ea084c18d01d2061417481af126e2b7456f83550da20422115c1af1ac906360d7818518f204c40c2818d0456066c2b180e9035e07a41d0804f07aa0f942018efb084601ac18b44239ae63c346a443e599a63c3466543d59a8206646ab43a1835e05b46a1422b81d206bc49b8aa904562b7c7868ad4845703a449b841d04f6013c0d7822b157509ee49b843315b106360c280e9126e06bc6bb8ae11e1a13e20c2c0e904f606140c685331e1a0d9c645418d83d203a449b8ab0830b04c413d81850bd20ba417b83ff01d20f3c0c6819b03d20e3c1ab82cf1dd6266440a87a91cf620f478687551b490d5e2a183a10552534c29b889f06ae338a1d0cf2b19b90e3e211816d1b21063613d80e9126e06341ea8f0d15d60d9ea698537113e0d5e1d28ebe831b09ec0c282e9079e0bdc074893706fe0d540c685471206452c1d087a902aa1d545874355926e0cb20c6c93703422b140c68ac8865b108c58442e9809e108c3e0418584f603a40d08185197a0634662418581d209ec174832d030a0d540358da90da236d2196c0e904f607a4174c93703422c74592818d8bf6534c0bc85370af24b3c44f87ed0bb20e940c685b884f703a449b82e904f6013c196835706ce07a4643840b09a232c21b3cab71e1a2aac1e3822510d10d5e196828713321fac074893705d209ec02782f707f60f3c774889d03360d5c0358af110a616143038ae30a523eea1abc0e9126e0ba41fd827b009e0bdc196828713321fac774819b079e227409889ad1ee90cb665980e9126e0ba4196852306ab09ec02783cf05ee0fec09881e906aa102c2688dfe86ab170c0cd8d8d1b66023436085091f463e6c46a859709bd0cb649b8b1085d306141078a8f030a07a41078cd90816134467c420f841e0bdc143899b11d6266445087ab07fe03a409880210a9a036443b85a902b205d449d835706fa05b40cb8f57026608cc03f8081180a2a542df83d10361083e057804f10ee05b456881e91a2506be1c6842e830b03a40c28d0b1e1a516467281e9159506b616f811308e200440d6418590ee2c441f2816d85b638b2098c0af01d2061410782e91aba0cb448b80af01d204c40278185041e0ba46fb816d00d632b40d781e91b2106be3d88aeb035e26820b6c32d122e02bc0748131009e06140b6820f05d237dc201808f0cd2266465689891dd600340cd8b18865b03a4174820f026233ca174c2e90a3a0e3a107c0af01d206140b68131009e245c19683670a7201ac1078c7904572b640cd856303d20c5a107c06b0e2a100c1e985c10fd2131417b87ab050e26644cd898911d61ff43fd87870f0a187c558819b10e208ac3638959128e083c1aa837f176d187e14389991dd6066c44e8ae68a7314e407480af030a2fe229cc0e9122e02bc098818502da013c1e9832d06ce14e40cd85c1050e26644c48eeb22ce1ff43c086b90ce216145dc45398ac617043d8899913121ff43fd86b90f0219c4586800d0b0a2ab21b3c0e90262245c560836700d607a466c436781d2245c0578131030a05b402783d3065a2b0479685c1133226248b387fd0f021ae43388cf70d7e161462f432d86ce0cb4291c06b07c913e60f48d4c87cb07a46cc432d815e03a40c28d6501d202bc0c2816d065a04c4027836719660fec17b819b07a61fa41148219130e00346fe4367922e2c42196c0e9026233ea0c2c5d722c6535c0c281770b5203447148bed09f2006c8dc8ed0831b1a144b8416d922e03a40578131009e05b40c6832d00d6148c75e838f1b2e0d9c0f48b1a871f534ca6a83af12390d9e1b381e9156e227456f436783d22c92196c0e902da0634098804f122e0cb41b3838f0bd20f944cc83d5033614cc7758d6d0552352a299ccbb055232421eacaf105522c6a1c7c9b11bed0d9e05792c9124637fc2f483e5134221fc91b837f03d22b7a196c0e9026205b40c6804f122e0cb46b1828713322c3c0cd8eeb19610cb60b68dfe831b04c467c416d81d204c402789171e1a477c0c6816d05d2023c679832d15ba07a46a3432d8e9a0bdc1968da919162bac6d283cf03360b3a196c3fb078e0dfc6fb8669134207a443f861f246d0ba629b88b482db03a4098804f122e05b417485851a9d0ba617485851af10ba61748585071d0ba61e382b910d21c32111c3c710d105b60748131009e245c66c816d03d22a9a0c6c79b0ce2113428e8de50db614e20b6c9b903d22b1a098c0210a9a12fc2d3817502de236a074c32d07aa04c411180e9031a22dc299877106ce1d1c6ad816d1b1e0dfc174416d82da284a3b8c90f1bdd14ce19683d50262088c48780e9031a22dc7be836703e214cc3a38d5b1b1e0f4c1f9837f0ee207ac50047718d864fd40f589b48e8f294c0f58d828a6729a40f58da0865b06340578d28844f0dfc4a6422387aa04c420c85fd141a4c9c0b793e5124e05242248c4f031a243c1118def044e065c1be82e99b1e2534655422787aa04c4074818d1b95088e1ea8877031a33c20d7c87f035d06363b88130830f07ac68940e9922e0104074416d83d6336a098c18707aa05b409882231892) (q (ReplayFast.packedGroup 6 0xfcc8e3420f8d7e37a20fbc38d1ef107c6637843b1955075e276855a83ab078c0dec0211661061e5ce8817030718d45a7416d815e00343fd81830f122d820aec4050802339209ac1950253049c0ab412582e22fb2074c0211681038e48d88ef1f4503760578c6e81b702bc69640d9965a078c0f48a78814f078c2a5406983ba152a026c021015e2d7c0ee8ad0804301a4074804d0042213c0e6839501c50086034804d0042036407481990bfe14bc6e386e7065202f4425912b205603fc2bf404d80d210642fe802101d2013435480a6809b01a407480db029a47f495180350099036e03481f101d201a431c80d9004217fc297812901d202bc09283ef00d230d409a80dd01b646e420c87ef0342065ca6c8af908a61144151801b060e1bf2026c55f009a3a243834135804216144d7412581d2008403480d90bfe1c0c2978dc7024904a69f28068824b106431c879b0d76210461a83a70182073475488e70dfa04a432b87530c5a062c2af404d9d12013208ec93f236d038e09a88470ea501a60718f9700d203a40718c3512c636f2034c11d01d2038c0108c3512c601a47db80af1d7a17ec0bc92ff0f5204942f494d307e2298c40a899913123b043fe406981d2038c0108c350a6e05e42fd811d015e17fc2ec86d10f3618ec2978dc70ab205440a382cd03ae01a402782ef09e2430485f846d062a4272092c0e301d205b409283290552079c58e41258042038c61a80e912c6071208ec0e901c630d42eb81a10bf605e429b857925fe1e343f984bd0ae1038e08e81f701c602bc0748329030e05340de81eb1a8605340c7815905ee13bc47f40e383ee03a408e814d0652008405780e313ea27e40de818f03aa27da071c1f702ba04740718124839f0bdc1bf88fe81c703a4a2c8021147206ec1d2814d25460ca405781bd041e073c07182250b4e28bc0e981d585ee0dfc32141cf94763c1c4f98a2a81c74a8c0a686a5037a06ec1d483c5074a158c4ee80e3092e4a7c7338621056e21a44ef40e383760ea41e283a5065251640ea81cf0b4e4b343c080e3056e38645e640e387f221a40718a34844b05342ed92cd0ab61e7c3b7420f944228a42088a1c83ef0474074816d065207ac6cc416d804229920aec0e902820476303815d023a079c0fb415d8042083c05e812501d204740cd81e702ba102c786839525ae218416e8bcb009e0e9c4f88f2f02da089404686c320561d8c81a4225945a09e4507415d823a079c0ae418d83ce07a450f411d81d2083c09280210bfe04747868aff154a2a8c2c2923d08164b5c16e839510c22f2c1d38f2f078a38443c0818d0ff5083e0748125004217fc2c2923d089a146c35284b883ef00844ff416d946a09e450c4125804203a42ff80d9024a516419486e710ce05b429781f7041e07ac647420f8dce07dc107850b225607ac3618db0841f07ac6c441f78a2244ac0f581f7190a1af464841f78a2244ac3608511225607ac35f8d8a82db049407483290bfe516443380d90042298401080e928b215fc37385ff14a2142478a412582da079c01080d91b8e17fc29780a70816134437380bd0afe40a4092816d961a0364053840b09a200841ca816d085e2b620d6c08b15f905b6588895b050e26644c4816d155e3b14124416d93120034587415d8042354206cc0e9028203620aac9030263452c0aa8b10823b00846dc89b2821314ec07891b681b32a6c01081e713cd029e0108fb280f7054422b855e804300849f280d103ee03a40c28937015e17fc053932702de10642fe8a0d116e4f943f781a10bc63d5c03d80d907de047457c40d9908203043a886ad1d5101ee1c4807a814f008499393e501a2249420c85fd141a03a48dc816f014e115c01e91b91eae23842af4021835a03640108109026203a40c28937035e35546b78c7b15ba17a40b6815c835b03640748185126e07a458440d9835a042406c804f07a6179c0108131035e083c1128d5302ba31dc62e806b1c7e31f20aec04f07a605740358ccd1c7e35820aec19b1c760574665422583d206b2107cc811ab2335404686f903d235d40358d4c835b0424010813101d21fd449b81af15c21ed40c6cf31130d036606c816d886600840b681e91a850366010827b01d1008607481850262042401080d9009e24dc584818d0bd20f4c0d68ca118ca38fc65c806b03d2322a0d6c3ff0bd2066c02783d305ee07a40d6893d09f6261c114914b19ba205c035808e835b3614675806b059e37720c6c19b197a37844848d0681b300840748937065a07a41c740218212036402783d30b820634143899913121ff41ff82f700421fd40d6893d041e01ac785420f81b2013c084818d050e266401082f707fe06b43fa8f22835b04243f4804f07a603a449b8131131206b40cd88710fea083c035892d04523272107cc851dd2335a0d6c7f5035a3ce449e8ec500d62ad20d6caaf15ca00340358b00831b03640278021021204c40748937162206340358dd3196602346fe86f919f506360cd8c931b1a2424672415d845213ea06cc20f004205b46cc4021868e04243fa813101d224dc20e83cd0042013c06c828710d226644d081e9131221fc0c6822502b906363ce8aae81b30dfc0f48ab9160a2534565402181d20d1c08485c1026224dc05784150042153406c820f0b4e16740ba816f035a) (ReplayFast.packedGroup 6 0xb84544816714fa2a2c76f80ad06c650a4499899880c7018c560406995a2003401e83dd00c60b841ca8431075e052c362890080c70034628803c80ab00347d6803d807a018c0348055181e003497080a904221c941b883e9036e050c6898d8119b210042f585a10b3a167c00691bb18a6365c1e98ec51c7e261c8a78d8f1b32161c4e08c170f7215ec09e81592976180202ac05516e601a6031800d01520fa40db813323760844970805503c601a40538bad173e10ec3c48581131a2e94472831b1f4a3582053c00d25c202a4108872523760fa40db813300d2078c0538109023a3e945ca411d85820fd40f18b9b16d2257c5c9410983c62442053cb5116ae10ec3c48581131a2d4c4728fa506362d2a034c1e316bd018e57380a700ab00342498ae7001a124c586800d0926015445b8f3502da01a40318b0f1582110c4c9887f0582072c56c4069801a124c01e8a9880ab00342498b0d001a3cd4249803d00aa01a42218131130d01a6006849315f90156006849313fa00f473b8f3502da01540c281af00d22b041608b1103da088c35c899715bd01560068f35092605b41e38055035e01a40bc819506fa2b041608155246d01a66798add0cba2c7202ac00d09263cd40b681af0b022b0c58b8adb0582088a01ec00d228a2b9c0069145014e1314006914500d202b40d0816d00aa0c2c9f29327083222dc0688925007a2b9c006914502da3cd41258b0c807b054422b807b007a0474084825a84972b041608b071e4e2b62083c7ab020d08ae1e8831e84331bbc190413790663dea077c82b01dd018e09b80628417171c3e641f185c20ce20eacc691d8d036600780d883970f1c11541bd90c20b8a0aec3f702b9052e2b1814a814302840e5415b905650d206cc01315090256290820a80ab2b9c586800d1e6a01a40b683d30c0e01540c281af15820b045888b0910d22b6202ac0690fea17fc433800d02da3cd405680eb047606bc0ea847f0a3a3e3c8158055003e425c04a8045111a220c193406981b207a46c081e91b2e07a4034800d00c6003436f80ad02b645dc2ff907b0fae07c47bf8d7b0b0e413a06cc1bd15fa2c3c06c81e315cd036600680d914fe003436f80ad07d63d340ad9177243621043eb81af03e207560ea8b0c83e3065c7c78195024e113a0eacafb03e23c944d0887f0432161c57181d51a9d086657481d515b507c65618587157907561e382c1045503660b680d8837b0034185816d1f2a1a5c57881e3052905b679a804e81d312c42c884b8801b06f40ee81d5001a0ca454d40dda2ba006a06dc025182d003606d800d1955036e00680db01d2037403581d482cb26240f840dd81ba003406d80e983c227fa06ec00d195e003406d80e902da17ac06e81d5072a0f7ca4181652336086465883d31c7e318a10ccca7115231820b6c00d01d207540f98cb282cb07541ca83df2906466c0f9885728be13441c086b907e20adc5e28bc917662eec378947e81d3003406d81dd1561036e074800d837a00340f089e6809b216ca2f839505aa1a94a7092050d0a1d8c25b400d83aa01ac00640219076065a006c00d1bda00840ea804d03e600344098395233605947be83df2906092c1e782b3065a37c2006c04d03aa0e540b283df290607cc01080af0b0200340b687eb0432067420280db079e37cc7d28d6105ee315c21d8941130d0866057802103aa01340f983df072a520c0b28581001a05b42f487eb032e05240a1813323361b9c7be8b6112f609845c68b5513160f3c7128fa50d8608a42018987012e35848a5919905ee1f3440a859f0b3a08641a788351e2105b65d78e0d1a7a383c684819d1f4a0f3c3f48314801b160402681d5072a466c0b28f7d07be520c0f9833702da06742f5800d080a0d1c7d282cf120e2f4a167c3cf17ba0b3c77d82f71aad0d1e026816503aa466c7be858103e60f7c1ca9483066e05b400683cf083a20f43ff808f044100360ce83cf03aa0e541ef948303e637fc3f4800d130e0d1c7d28c0117be0ff44be434783aa07cc6fb416d83aa01348cd81f307be0e54a418165066e0f3c7be802104c205b44c3914b173a0d8c5a74337804202bc0158e57066e17ac69886070ae50cde72b82bd04c22d745b283d70a1250d2196c405065a241c678432d9bb23bec67f42b3902609845c48ba31c7e2d42125c0af005634846998e570a1215ca0b2c1d5072a466c1c094a7231e245441f8111032a05f402d84b118350136026816503ba2c1a026c165065a01340ea80af072a0acc1258197032a05640b981570062077455085bd154a2a8c0068907130e453c27480c302260b6c560424b83aa3e9415983950bd606741f0948303ba2a841e78aa51526198c547416580422e4c0108b390042075419682b3068e01347d28587182e0c1c0b98b3d066e04e40cd816505b61db459d88a7165d05960b283cf16762cac59487cd07fe0af41254347866e066c196804d03aa0f841e78021072a0acc7d29483167a45bc5958b2905ee0b3c59c4337804229d2196c32d03ba2402196c02112222cd218bca830b022a0202ac055106d0c565fe8401045248e421d4261971e2ec42f48260860f0e540ca42e9872a520a130c4c517620cdc5d6826116ad0b3651f81e116e907560ea8c0685471b0c78c427b871a065213cc37f1655092641f94a68457))))) (q (q (q (ReplayFast.packedGroup 6 0x15440b086f308810666016818d1b2e463ca53814310aa517c12e85950646537c1f687ed101e0c2c0cf8a3d00ca1e4424e809101ca39bc1c680dd013a13c4031903e812309146be402d805a02440f98dff031a217448640a19bfa29942878dc481230034050800d005a0fb40488daf09ae451404f8749148e07545be8ce5018a0bbc05dc0e50e1e02a481f409191be0632016c091033200b4414809107be11a40cf87ed0646517c8c794a701e209741e1840d007a2f3c0d0403d9c4e0a72016c03d005a02440cc83df0ac6067c3f6918f294e537c42d88051ff6394405d832308d201dc0c480f1078610346708b9d1aca058c81b41a1801a3152016c1a1005a045c6ff41a19b2e00349ce86051b5d00f601e8091053a06660f98dfe831b003461b40a19b5a14fc6da40919b3214fc03dc00d1b2500f6006803d01ca01ec7138df9291e37fa03dc00d1b2633647378d971b32365442282c3092a410201ec07b1c4e00f203dc00d1482013e29f8a46807b0034539948f14d900360068609007a10746e1400d809e182400692db0319013e304800d03c2013c0f38609007a2844304803d009e079c4f68199034e182401e81b9012200341ca804f03ce1d0452e81a10b0217fc1b1899913123e748b386b90f0227a403d80a11f9106e6304804f03ce00f4508804f03ce080c0488609001a013c0f3803d0e8229740d085e707b238fc4f24091809e079c0488609007a29920d3c609009e079c01e800d0e8229740d085810bce0f642e181a7012217fc0e28a0b148628fc1b18e3f0b0a266451d89af114226242268f9d22ce1ae43c081b91eca191a0ccc199009d0786628818c8343013c0c686090332079c01e89aa8333182401e81a71fb106360278609007a2372057cc891b3e0a9466d404f8c1200341308c5104c218240068199031a07fc96d84d5151e07ac16c8a9d1542182400681e10b8200f43a08c35009e179c05783d30616102c0d083dd0bfe03bc37882c30cce0d942c28999133a1ae44c4887b0ff61d0c3c0868d072a3aec3f18a99247e226c2eb844d0c8e1cfc27f877b12cd07ae0f581e083ff06340ff41e19f8207fa0c6c2610c1200f40cc800d0e8230d48dd914503c20b3c027858114b607ac6e58609007a00343a08c3525b618240c6899913123b146f6418d831a37b434780ef199d07ae0bb838b0329078613081eb04c2066412a81e10c1200348a291bb007a1d0461a827d0b022e2213ec1e10c1200348dd809105b22e8c5a88c4725b62e7a12ac6070c12003413092db0c1200348a291bb007a1d0461a82550b02294a12ac609001a46ec130803d03321d0461a85e701220b3472b82d914ce29ac4e78a250d7a38fc378840304aa48841cc8a3106ba09f440c42d98c12003401e874113510b36304803d001a1d0461a85e701220f4c2c08a6714d638fc509426195ce182400691bb007a0b620ccc2cd03322c3c0758609001a46ec3a08c350b0237ba0ccc2cd05c609840cc81e101d6182400687411e1a0c5a130c26105c70b3457380eb0c1200348dd82d98e82393216ac3a503a50b3e304886d00190b3616681ff83fe26ca166c2cd03fe298a166c26103fe28f2130c6091c4e003212dc2c5198507c64f882cb18b107ae3048c510019078e1bf820a831b02446f840af9622024604887ef0c12063405781e30832013c9f288fb110a0e4c1db88f483c7182401e8609031a02bc1f181f10bfe1d044db81bb186a096c0f181eb0b02273a12dc5ff136e18240578741186a0f8c0dd8260831b182401e809103e218240c6825b001a0244436804e84b702440f8825a831b0634301425b84b6287c0f08b5a84b7078c0f589c4842328d42218a2c812307c4304809104223ebc0f88609012223740f8821115cd06f675381bc8143028403a8ed88423182401e825b04210ace16282cb168908467c48609007a084214ac51d06190846108825b03e230d4304800d237609862c082cc84b710642fe830b0fde1824006886d1c2d092e7378a3c844b089453382c5196d089616582c7140108463048741001907c69bd81f08407182401e8a6083ff182401e41f18c1200320f4c3cf057616620eec073038e1f920e8c38d0c3a1f920dec6fb143106e65fa8530836f0b648c54171a58a080c0dc416d804a300a0b3c41b1f5505562d3867282973f14094413d924a0742098c477023b015c089410982e24f32035c225254500f6048800d05c22fa41ee8ebb007a07740768133173a0244035800d05c22fa41ee8ebb07020ba40c1916f072a10c41f8803d0b86205c4cc8b9b131222841ec8f9d03621ae4040942881ab0b045e840d180e63a6c3d340a7814e363a054cecd1b31029e1058d428123301c0f4803c80c73b3466c4055903639aa01dd3e5264e1b2c06a80d102de2494a118025007609ca01ec055001a2a6c8dd80a9007a0b9408d8529182e06f403140698f7239ac04840638b0e363a02ac00d007a0b9454d80a90236078c8dd85290926305c2c38b92807b003401e8063161a00f4006805500c70b84108839503fe0ec40f84055814e0154034830b001a00f41ee82e11d762fa4031811d0bd604241e98e3f162104765448a8b1dbe189a084c055161d029e006803d00aa01a4185839507ba0b8475d8be900c6029c58785c107a62c4437882210d7250a40568a98814f) (ReplayFast.packedGroup 6 0x3b3c86541b9874a1efa0d3c5d50bee4bbc63a9142834300b40c6830b01390646426819081df00b418580ef034244fc26d85d5181a0a9c29f8bc1013a334c67188291a1613c411141a1801a33d4077c0ef005a063489f84db0baa3034153853f1052365c15f8dff0446358a04ed2970baa2f0415384db0bee0fa410b88a52376314c04e81a1002e05d409e8e1f00ae06543ed82f109e906868a2852c83234c9c0b7841927ca1fbc2ea85f7033e22e43b992a300fa16e43bc8ba90a810496360839680cf11fc03340ef801a00b40778a19181a2852077c02d02c217545e080ef02c21754016913f181a0a9c29f8a350dfe20a41118a7281df00b40b084db181a2912016c02d166101365c4858316fd00fe41c882f175d00b6092803f009a00b442f92c300ca18642d3851f00d500b6016803f009a077c29f80ef107220bc53840ef824a00b401f804d2376107417784f1029a4bbc0ef853f0fea158c0c880ef14ca088c51740ef829a03bc97741918dce15fc7fd88c51ca240f40e1905502d306240b1c38d032d03be1c680ee824b00fc0ef803f005a04940b0816902c628420b4c829107220bc30c8a6b14e214942c18a4e82c705840928a5b02c64b0c2c18a4a82c700b421d8987229600fc1fb85ef083a058c27880cf14c206742808e39140d058e21d898d11ca261c8a587890baa0fdc2f783e9042e314c8a18015002e04cc18d816306fa037475c8d6082c739fc0674125801a14fc52f404f819e2e8a01fc02d0fea0c2c2b1803f009e04941ef8329291e21942349303252a0e543b481dc824b013c01f812190be4b0c03286190b4e147c0358d8f01e3160c60b404f801a00fc016807b07be218496b81f308d20adc0d08b3702c203c400680c5009e357a077c12512da064205dc5c70f121334267895d0735013e200819d07a61fa40b182f70f5639b440c88ab115e22b443888d911d60a14145403f97a6013c0c6802d007e02ec19480ef02422d145cf82bb04521e241c18b8d10c618942c18b82824303bca4783df005a242c4318395292a179424e83f10c6a2e74333882b133243847f786e9168103be59c9145291e00b41e9890b0bca2e7471f8b2e817700fc0c6802d07a62de429f8b7d0bda048471f8b70807f013c0c6802d0fd20674062840101760f7c1948545291e0204981890b10c60e5415b849d08d2039401f80ef1ac20bdc73688ab1dd232ba077c1171be21e242e380ef1965045e378882b208d00fe1ef84691fba04cca478329080203142f7819d047645148f6847f032a05640e488ab116226244cf81171ac237b417b898909ce238c1e985350f12171c2ab839b0aa20c74265803e822f199c6f883d30f1223a461840ef8452390205dc04f031a00b429f80ef05de13c406280ba81df36548a291bb0bde0c2c6cc87f501de199c41591891a2101b635f86bd1909013e0c6802d009e27244e189d30652523c4e789d70bda199c4158874809f0634016804f142e282c1ef8329291e284c50d882b0876218c4c384692296268a027c5ef033a063401683d3009e0f7c2a2948f01024c0c4319295056e11a4281806d14ca3b3c4ff82290d9e28cc41588ce80db523c8a28a6514a2056c530404f831a00b41e9804f148638fc0908a3a805b01b408b8169005a217c96180650c322e142d3851f00d6160c5d0402d805a077c0b4811700da217c96180650c3229342d3851f00d6160c5344169822e01b4016841d061614fc42c918f294e517c12e811e822f00b40b0800d172d01b6016806d022e059e0ef8b3a822f27bc036c02d083a0fb403680f109ae14fc67d8a11022e2d54725883310aa0194a2f849d0b2a060c868411783be2842036c3ed0bc200b420e818d09ae01b408b880f0bda059c15f885528be1ae42ca813700ca127407286350d9a40fa09bc1ed026e140c24e861682cf01b41f684d7083a274c42a806528be12742ca8136822f00b40c6806d07da135c20e8117057e2154a2f853f0b2a019424e80e519c2060c81f41178a7e275a036c3ed09ae10740ef806d10aa517c2ca8065093a04dc530406da94e0fb426b87ed083a067c03688550646517c29f816680db0fb42098a64809b00340ef8a5e805b00b40368169009a33e4016806d02d2013408b8b9b07be219423484030fd606740de92db1ac60bdc7368eed1961045e00683df14da2eac062819d25b632fc43084691ae23bac7b9404d90b6517c0268bcf01e300345ec404da94e0f7c42d8469064603c43f6819f231e517c12e83c307e22f3c006885b28be1ae48c791d9022e0f7c185846901020ca43f58161009a31046158705178630742e2850703d105a6036803d19f201b401e8b3b02d200b4036803d07be03140d38469035220646b141a98de237ea0d3c06d0333218c0c6416980da00f44f74161801a297a036c02d00da04840b08d9710b206a20b0c00d005a01b409081691b5904868a284f105de01de40780e50e1e018c125903e80db00b40cc8d97101e0c2c2f083ed28b2463ca53806d273a1f0c03b811f90b2517c36483230caa0fb43f6819f29c21e4434d81d1012101b600694a70266463c04085e10bda1fac5bb8d871482337c6ce819d080a031429a85c510a60c8ca2f811f02421e0435c806d191a0f3c15d8229027e093c17d82f9119a23448a788d711f224c40e4894b0976)) (q (ReplayFast.packedGroup 6 0x2e7a057c3c7059647941118bf68143059c07c409d83be2eb2029c1091a2101360c691bb013a310c2ea83e9228604cc4528081042e00b42598855105201fc29f819500b6014c1e38e79009a0adc0d382231ac206f45ff80a10cea1a3406d40a183be2d9a026ce79078e056441886ed009a17b440b8999133626244758eb31ac20844165816723ca2fda026c0a10099014e0c68217032a016c8dd809d18862154414807f0a7e36644f08053056e30441e9816d0d1a30142e586751ac2367c3c480ae80a7063410b8053005a08b403f8e1910620fc437680ee81f328d47c189d4809b0f1c07c80dd009a35840f18e06809b0f1c165904903be013207cca4f14b229cc53880f914d503be0c691bb10aa20a429f8d990bda205c4cc89891a2203bc084c43b1d8a367a077cd7f0b06368204ec18d18a646ec10b807f0a7e158c0ca805b0212045c35185930ac6063429f807f2376314c10b819500b6042408b868d005a21541f480591c86027415b80530baa450c09988a5002e08b42598829033e183407783f10282069c11181bd0387077c5b441bd946a28c44ee80ce834f047c0c8ca3713ba29cc1058a6a828300b41f48217032a027415b8d9707a6278460786751b01045e40f84b482131f5475140ef856a455c4ca826912d20c2476e8e211285027611682711dc220c203fc38d0212063404e80650b5218641c685d5005a01fc8a294a50c4a0bcc0778197032a0d4c64c93fb298e13fa06eca7303be2ec203fc18d013a01942d4838d005a103c89f853f0baa06f47a8811705e6050497784d70292050c1d380dd00fe030c0c881a7093e0bcc0b8807707f2059c0e19067214240747a5823d03be2c9a0e1c1df0565069e17986e70afe27c421281d08323127c6cc81910f520dd40ac81a6832306446cc4141871a103c728927d1ca60aac4ca89690f4e070c3f04117805a103c7b182f31101027604e838d021305340cb40fd83be2cc204ec18d10aa0e3489f85d5005a158c0cf80fd228a2bb404e82f301de492c0cb819502f60d4c8ce93ff105200a40a040ef871a14fc08481c5022e0ea426b409d831a03f48a2809d10aa20a41c6802d081e44fc28c80ef0466027c9c684d701860e9c179901703a107560ef8b3283a327bc4df816514b6097c2c441659332262421d89e881fb063442a913f0a7e175401680fd0a5a05947a882f3038a3ccc94f901713cd07161c6840f05560ac44ca8969112a1e9c3f181c386de06520b2c1c5031903f604e818d071a00b489f853f0baa158c0cf81bd1ea203f497784d70292050c1d383c5075a037464a82f302ca030c8ce89e70386405a0c8cc1116e60a340c8899883872154414840f0c1a16e43bc854106ea1dd40ac87e30d1a069c0b381c303be2e620e1c2cb03be19d45c341a79b2e2dcc27488ab03232624688843b127a32220b2c40f00fe0aac15886b3043a1c2207ec18d0baa00b41c681bd1ea22154373809d0bda20a4207913f0a7e158c0cf8ffb1ca249f41798e5305560dac376899504d225a493585410fe616e4306816503220fe440b89991312059c21d81c3044a40f407e90ba832306440cb814908c612bc34681a707a62dcc11081d10b8e367a0e8c2210d22172c76541a796f636c464882c90d2106460c881c30876261c8a5948716f23aac5b841919b6232443608d8a82cb17b44f083f9102e26644c489e90876298a0a0c60d19364f143bc8e9d0a81047e0ef8b3c822f02c40a181968213103c10d8949192903be57686d701ba169c0a18108813b063489f853f00ef2e744f881df1b3100f65d88db503be29ca016c02d031a52c4663818d296200b42b1853f007a027426d83df0a8a3f74a4a8863252a4c0c1ca8143080e47e40728077144603bc96d851f192d03be5af80c5022e34b204ec03d031a1754a58802d00ee17b407782a71782027494b882909e2140c08f8191034e050469685ed0cce07b44cc86bf02c9069e20187f50056488463989811a4506462018c6b1a2a1afc910411f943e289c4fa86bf03d903be077818d296200b408f813783be2d7a08fd4b11a2501de0c6853f296200b4698403d831a52c401680771a5e17548f18bcf007901de0c694b1005a01dc6068d2e80ef03bc0c6853f0baa52c4016807707d222940e29143034e0fa42ea819f0fda21546f1945f04ba024203bc1910bda03bc0c694b1005a069c29f85d529622154a53918f28be1ae412e811f09e20bbc03b813703be2d820e2c38d037b457410b41a796c6077c68b41a190aa11aa0c8c0ef031a14fca58802d16ca077c68c40ef831a52c40168a22815f27cc3fd402d861600b40c6913f09b6175405780ef054e14fc5e0809d105213c40d3814d19b634041118cce81df02bc0c685d5005a136c89f80ef0f120a9c29f88290876261c4c6914b11ca069c099830319960a1c67240af831a175401684db227e158c0c881a1015e06f41538bc1105213c40d3814d1be2088c6ad41c397e21afc35e8c9e837b02bc0d08563005a03bc0c681910baa136c89f82a7178220a4278843b1e4e261c6b0914b12ee3592057c1a10ac600b4077818d0322175426d82a7178220a494b8503037a069c0a68da30bda02ba0dec18d0baa00b41538829178206842b180ef0322136c2fb8c870b0606f436b8d78837b1c3c27882ef0fea1b9c6c089810d86) (q (ReplayFast.packedGroup 6 0x185429085270b4e033c05d86190a4e148428180a103b62e1c3608b5f1702224c5c940bb96122bdc2c18b06813f012c54d80bb01aa03bc04f8d3f176206bc47e866d1aee342c6f4837f01c602343608e09072e20a48d5409f813e19b459e409f907224a44c9887f131e234c35f85cd058e042404f81cb172206bc6ac410996ca349c47e8fa3199103be0ed8a9a81ab066c1e493911c1e34f43f481db175e06bc47e866d22e635d46848de705ee0ae4114808d0d8604fa05dc04b153602ec41980d503b603bc69b8ba7035e23f43368d6d1a0a377c1bf808d024903be41983f90b9a1afc40e8929172a34ac0d7866d06fe027c6aa40d583b6035441982c71a5e088c5cd81af1ac5035641985cd0d7e24a44c3914b12ee0a1c06a809f01ba19b459840dd99d223f45c340d596be06bc68640bba72202ec7058d35105e076c5d281af11fa19b46b58d03044e377205dc1db272202ec47e8b988177076c9c88dfb272220bc06a80bb0cda2e6205dc82f272202ec5aa8ced035e3d7466840bb905e0fe40cd822909f602ea06ad39116c206bc3368d0f1eba348a025ca9b0096035460681db172903566fb80b101aa076c07788331a5637d45ca8cf31bd606bc1608c5a81ab0f2c2e781db01ba0354077c8fd172903569c8808f01a903763368b9481ab03542818df519e62ed46e640d5a512184c5d38b8b16a6179471f40b1a72237ca025ca9b0162012c60680d50ba6215430c85210c2a169c29380cf0bca303407780dc81fb132423b8f69031d03be419850307d6278c8d386b903da03bc16b8f4503b61f145c040ef83b62d3a025c04b187903560ed8b9c809702c454d804b01de20cc0d788fd01f203546b1883304460b045ee40f992ee3cb206ac66d11fa20cc4cc8989088603e406a822281f319b40d78bf681df012c1e58d2f0cda23f42f68cc71c7e347a06ec1db168100f62e681390a6a00f2067c79b0c463aa205dd391185902c69c88c38815f2a6c050d39120d9027e4c8887d131e234c16383c9011a3d4c0d88313073d027609c85350876261c4c888f910fa02ec489407f973e076c58940778daa1eb475888c9125d01360168c350be6177c30a94d502f2534c0248ed3074a013426b404f809e301a029c02d186a53540dc94d2809f00b461a818d0be6175430a803f01fa53540bc94d300923b4c1d284d70f7e0136058805728ae52da020c14d12324a8c26388f115da063c9e4809f1c4500fe0168c35228a314c0c685f30baa4b4410b8615002a005c42f8e330a5900f63c4895c805b3474016818d292e00f401f802d00820134689403f831a00f42ea803f009e2f04026404f807a00fc027818d0baa00b47a8805303be2d7c15381750292065c17987db023d014e01e8a22809f063401684b3007a013609b8a22807f344c01ec18d005a525c01e803f031a217c3c780650b4e186428f806b0baa2f0402680f103a9013607889e8807f0634090803d831a14fc2ea807f009a0a9c03286190b4e00fc8a294a500a6013c01e8077105e050203bc09d015d014e2ea814d03ae4a8a027cd991b2e350c08b80ee807f063402685d5054e01fc016803f1ea206ec0c6807f009a00fc0d380530baa0a9c29f803d01ba028403b8108807f014c026818d0baa47b4153807f0a7e0fa410b91bb228604cc067803f009e0376417809d90660274537404f807e028407c810906fe070a01fc04f01ba00fc41c81df14e1013e73c819101ba35940f8804e80a701340c685d5054e01fc01681671ea2014c0ddc1bb25460e9472882f31e2d014e0c6807f009a059c0d3853f00a5069e016918f28be3d8c4028e51003a0bcc4164167809a06348f6807f0a7e085c8dd80cf00a736640298d97022f20ac6ca40cf8baa068448a8472809b063402680cf254617540a6811702cb1f5c0cb4117a726157c2d384ed0c25033e0c6804d228a00b40208855105201fc29f80cf022e05060a0807780ee070a0a0c02d008228bc17b837f1e36273208bc18d0a7e01fc4148855005a01340209145019e365c6a180ef850e37244cc40cf9b3239e406e81411aca013c165825a809f0dfc0ef804e809b01fc0c685d5005a01343eb80ef1ea20bcc067814d03764a8c2af83a51ca200d494f8956819f063402687db0baa00b40778f5105e6047c1be8855105201fc29f8165022e02840848077019d045e0c6853f00fe20a442a811682cb00f4609411f805a158c2fb84150a9e074c0ba88bb0c42062c25a803525dd00f608f803c81df01341be818d10aa20a403f85d5005a12cc1f491bb228604cc07c80ee819f39e46b082cb019e077c5b5410982ca177207cc053014203e40e181df0446082c1658b9e81f305941c840ef831a17541f49143026646ec01684b3009a0df442a882900fe14fc6cc8e7903220374077820b03be2e8a077cd611ad20b2c06740af81f203bc03bc1df0566088a026c18d0baa00b40268f5110aa20a403f853f0212045c1798077005a065c0ca81490286059c1fc8563015e0624376883082eb17dc5f7411f823e050203bc563005a063403f853f032e06540a48143034e05d403b41a78312059e442854e828328dc5388a6b140e0dfc1f9878906a1045e6cc80539b2e3c848c48052821306ec9519225074a394494f879481df077c5b640af8bda205c4cc8989014210ec0b280af03be) (ReplayFast.packedGroup 6 0xf421d40f985c206349c780731b2102ee057818d0152149c30c882903ce4e3c02582d705c244fc26e866d0d3a167c2e988990176227c0398d971b2203e468891890fbd03e6573841f130e452c07c8d9881770e4c0cb826d032a049c0a2892728463aba04ec5ef013902a605480af85ca30e2054c18d01820b840578b73015e03049c78a7f0382030460b82d7009602ec05781d505ca0adc1e58b2901522cec59e815b165d07562828b86830b474449c8017001e06540c7839302ad02a62fa818510925174448861903ae02a42cf80cb004a01a40ea41c1a71e0b840f040d98cb62032057cc17271e0b8415b81bf01b2070405781e103df076c58741e18ba60f9c27e8072815f20e41e680ae8383305c0df82d70096030405d938f05ca1bb40e081850de207260ed8b10838306fc16b938f149106162fa88490efe2c840eb844b227602a401240ef9ba61bc467440d9837e0b5c02580c101764e3c0608ff681771484056864b03c204547dc84608153086422d83a51045018e03180a919c9012e0c682e10382140c2908527180e08ec17082d705ca03640a9814d031a173c0c280bb28ba0adc025946909fa20a4077818303922d5c4a88b4c83932e6c5da8b86817702ec6ca41c181b2054c0c6814d05c24b4c03981be82bb05740e441bf85c2301a06cc1eb01b206fc0888197031a198430c85a7091506fe06c82d7031a07042938197031e4b4c08a838d036503a6074811481b307ac0df818d03de148406c41ef85ca0b840f581bf0026003c0c68197031e06141c6818903de489a0c2c0c1030a36520f7c7d728d107b61de8ed683d7173c0c641bf831a065c0df85a70aba156c32d845f0a424aba0dfd4311d923ef429b81bf05c207a60398c068397304c3d58bf280ff26644d0898910fe10a403f844303962d740ed8ace8397072c13c81db152501fe696843b00fd079e2d093c083c7391c96841e18ba23994a1841dd831a52c49598a6103b22c320ebc5f5076208b41188e4904b1075623a913b0d021dfa0e8c8551d7d073688c872f22290306060818c838b126c24790a2830b24dc0c281810075040e24784a5215d03060608dd70e2a030460b88fd0d9610642fb8103109220943a886190c56116c065802482cf13742fb85d5107e052449384988183305c0b380c1181a19b461e8c3b184a1bc42828bb482cf023460340e39f022512046c2a912c2030447e85f70e2a023442884e109a6087c3a885550cfe18ac44c81030d4e116c066825102ce009460c8bb9152e30540718be2811b23f438a870f06b2030c0e281670182218c06689c70aaa07bc0e681d103aa023464e86f10bda0af44a9882b1ba1075637885ed15620af44a9882b161d023637887150dce02347859139105632c2046c6c1011907466f88b111ba632cc0718d30811b0af404690cb021640ba0e6c7150dce1c3c04781d1039a2c746f08d391c06229c65e41d19c022c6c6ef8cbb01c634da0e6c7ff0c81071620583590bee48340878f66838317dc33041039092231a06ec52125cd030606088fd19f619b406e913f11fa333447e81030382336441981cd19e61ebc17f8ac1198e0dfc17b8e810389073647e810303823364419913f01f226644c48443038b303467c41c18552225c0b38cf319f22b042f6882b013a0714663410391fa19b408185cf030a24dc4e3869d030200ec66c410391fa33c2060c0c111fa226467340dd83820372060c0c1038221242aa80dc8183030447e85f71092231c67840c1898a11fc38a8c0d264e040c12888fd0a8610fc67c86bd109203043a8862b0d5a116c24790e6838b218c06641c38d7a32720dec7451f3906ee0168f6b186906e63148e1c835f260c0d786c1041d06be77a8de6835b2abc35f8b02834f3aac59f86bf171d06867878b8c83372ad477b8b00832315fc199816082df00b430a85f31869059e26d818c82830794050413f8e663a643948739225904de1e693f4824b17d430d8612801b003413f4121801a163a08fc575046a0ac207ac0f51132279a07ac0f501d61a8c08488490d4a047c0e687d3153e301a08fcb310a7e076454d40f586b603d408f8839187502260d6808701122eea08fc6a5187103d635181090d4a047c738853f01d61a8c08486a5083a0bc44248c4501fe03d480e8eb72081047e3518109109203ac352841d05e20b2c07f901d0d4a311407581e502420b2c34f868d0a7e2a6405e811f1e7e2a8a090c53f154104264248109022d047e2e981a0822f105c12c41099a4a52d206ac3a5284d033e006875d0dce0f9c61b40af8a0a412204ec5cd0fd2066c04e40a1801a2c2a039c18d00774e4404f87ef28ba0a0c424835b0b4a17442e786190a4e2a6c05080af1fea23f420c932727ca07340608f370ea205bc08687b725364d4c31586b507860fbc139844b03ea01cc01d837d1a3636dc6dd8839045502be0508a9b013e212430c852728ba173c2e885a506b60a0c3f79391015e23f420c9327039a030479b875102de1edc94d8fbf26a618ac35a845b07860fbc225803b1b7e308441c868a815f186429381db16662e542c18b808143027c05080ae817703bc5cc40a190921864293945d0b4a0d6c14187ef272223f420c9327039a030479b875102de1edc94d93530d6a0f0c1f7844b0076307a04fc04b013e174c42a8c0d0c32)))) (q (q (ReplayFast.packedGroup 6 0x21243dc896f01f222648bc8e46817b027460740b584e61c540ae80b48173149c03f876b259a05242318fa8815b159c2b290568113414c2b490b48107020c04480ad096a02ec28c80de815b218c90583950fc9022643183950fcd020e23f86a501ea1d6405c9295095a12ac0dd87cb10c648cc98182b7252a140c00587d3017a020c0668a9f09b20aa43fb87130372279c0ae8089206240948078239203d020e3e587d303220f6ca46924705a6102413181fb0e1e03940418a611d9e29440569135205e540487e40ad8d7a298a041c70f010603240c180ad03b2077435e8dff03522b220c8c7d3024e055c0188f3302ee1c4c38781b313cd05de0d389e6817b1a340938469080e05dc42183dd268e328c79981a714c215fc4f789a7037a27c205cc3950eb203d435186a510c61f8405c84090e26519c05e81a10bee033444b83590c3210e42b586e70526099418280f9186a06440ae80010112003481241a18eb2218c05c840928ce1c4c05e87e101ea1a7c3528127252a134425580f903423ccc0e889e6837b20ac0de41d18e26069a062cb31018a2f4a05cc86301ea1a940938619087212ac8fc82ed07ba11a421a840b01ca03e461a8189017207444f340b9805a02e207cc5f301f1074626b81b38192060c61c81d9154a1bc454741a190c60684981840923f6524c2689495017a1b9c6518c35074e0ea446387930b521adc435829706e606440d3c6e702ba020a0c8c191000227c43d589de834305d454f413f834e068209cc13f1d3206cc74c87210e5a432a02ec68900ba17cc23e413598122a5409c8be0804b0fac0c681d10049049678182ae804b00940c6938f07d6086c2fb8197024a0f9c09a4025831a00949f8412b825604bc0c74025831a0fac0e88024824b00f401b82111d6900960c3818d0406149c1f58521024a4e3c10d85f3182e0f9c3ec80fd0049087e42a818c843713dc0c642198b6616bc2b8856f06f5085610a84c300fa044a10bc18d10ba10e2108c03d014a25cc7dc40218042046a107c2c117a5082e0c6885d04d5039e7a480e6840752ac0c641ff8a0a305a06cd33901b2117a05dc4b70176305a0fec43f182d07c640387e4837306e465287c682ab14dc90c406b812a01aa013c0271cd101de2cf88a2804f214c0c685d3004e01dc34d87d30fb20db4404875b0f4a055430840f788b63e040f8407780ee03dc0c685d310a64e441f3804309fa30d401680fd03fa0db43cc81d683fb063430c81f59042036a013c07701ee06342e98853008613f401387e70fca1e6489d81d788b6036a013c18d10a6174c30a85a90c32009c350869b0eb6174c0eb407781ee063442991df0a3e01dc14041d786da469c3c883a91c8903de445818c810f11dc00a80170d2901462d48614804f0634444874b298a063428f852b273a149407b802710a6174c75481fd0f32116c19981f50e9e1d5c028896f253901465e68050804f021c013405183ae01420fec74b06da06320fac7991195010e42a879b1d520a7c91980430c3107ce9c7803e83e31e641b641ef8be606320f0c8fd0319075e240848d214d06fe29381be83ab218c0e1c2db240907063ec80da837f030c01081188367430c38d90c4830f174c0c6415d8116056e0ad8bc7185d056e35f81c28117373c5e286c318ad013e075804e810f08ec0458447010e2bd2045c08b088d049622d8f81048103e64bf861481df0f8c01e873503fa0d0c13740e9807a461a061c527023502ee25084a5091e442a057c6f1187902b60778dce815303d49a2409d8d7a360203fc59f2879012e2f88e3e807b01fc01e83e301760634054852703ce0b9416b82e125f20e4c387841b032e065409380ad024a1694025825704ce508c3c586b700b63a3a025c2d70152063405d807f007a0e4c0ca80ad024a16ec2d285a302b209b40cb82e10a4e4be420d81bf013a0f341f180af0c3220a49c7804b05ca0adc08a80c3066a08bc1e183250d7213cc3fe84b9130e263c346914f10f61cf40c184e9039102b629385d1015a3e3c96881b280ff02740df803d07c602ec0c680a90a4e186441482e505ae0b841c382fd032a05647d8817f022a01fc0618b5901d250c432585e50d72098c19e8781246a261c8a7914b02ba061a04ec0bb031a03e40df938f013903a601e839305ae02ec0c680a90a4e04547dc804b0d260bf4074892b08c5049601e80bb01520634293804b05ae4b441c9826d032a049408a80e9036643642314125831a00f4054852705c20b941c98195032e049c16b8613093a16b49d883e30176079c12b82671f62508c35b841b00b61e2c74740f9807a0f8c05d818d0152149c0f3804b05ca0b5c2e9835b09124b4438780f90486095c1338de51cf903e62448527022a03a47dc846322521b7203fc527022a03a47dc81250c5219447da403d817602bc0c680a90a4e18649c7804b05ca0b5c17082b725f2215401e85f30d2650c4603917318e21864414807f013b07bc5cd407f879a01fc5989489187900f6054818d0a4e4be49c782e505ae0b84039806301f202a4170818d0a4e186442a938f00e6365c05d8829009600f45b98d131b1e2b9c04e8d80807b03e405482e1031a149c30c8855271e01cc6cb92f9017620a40f3804b015a192c8d686b9087a00f45b98d131b1e2b9c74385c9044100f668c8da315e6) (q (ReplayFast.packedGroup 6 0x1a430c819d01761d9c0c8840f23de3a44225419d870e06540bd8197029e05fc8b2803d033a53640e58462833b00f40ce4171845e052a037c0c721d100ee01d818d00de05c429381110a56043c0f442458d8226120f4c18d25de135c1d483c5074a00f48c786e7254621bc2ea837d00d2064429f81e90fb625bc9c481fb82ba052a0f4c03d0dce06342ea8241056e071c06d80b9045e04fc0d7930107e60ad4376929d1ebe10a48a3948682e3063401d806f29621754120803d01d64b4430c807f0c2605c40fd939110aa1f6c3eb87d10dce039c05d92cd08ba118c02e86370c5211f402d815d000207a4332897912aa0de475641e9a1324214126905e80df00ec0c681e9048a149c30c8849031a149c96885d30b76186441485f30cc20df41208069056e092c16f81090726095473c813700dd09566cb80a7181d092e0c685270c3201a442f8190848b06340f4863d03d200ec0c6939102ca091422587db030a03e2122c18d02ca4e4412241658be60594a348537031611b2122c03d0dce091408481c6848b00f4373845d08b6003c3148479021203de0af82448087010c07b4245818e444a0cec477074606720f4c03b00d20e4c0f441fb9f8a398c3ed80e6839718a423e93ad0339071e188815f21ed052e43780548213090401e8244817335847508d5280ab0c4406390e6807700ec02a810880df01bc6cb4055831a17cc0349391032201943b58e2f0a4e04440878195032e135c0be8149074a0ea400d81fb0b5e13043728055056900ee0c69391048200f40a5803b0222186497c8195032e20a419585d5296205c441f805b01761f3c3ea81c70d4602e20e3c111007a057401e86e7048201a40758001049630940ff910d2322144a0b6c14325dd0426120806f01a301a4603403b829601a40c693910322090401e8195032e3f1409381891e06016c02c81150a4e0344424810904aa05b406493232882072c01d90451e3905b63f181c708be05b212ac1970faa037c0b6c06f02d904269c894b1029a135c1d283a9056a22544b4899512d63972068c18d048206547e28069272206440cb81271e060454293818900b2052c64c81092962053426b84a901a20e94128c3a912d20ad2084c18d032e4e4464c80df032a0904093818900b6052c034819104a21e84084806f039700f437380690395094601e818d032e037c0ca8241024e062402d939102961b9c0348f69037a18fc0e5c16d045e112c00081cb1815052e0c6824110aa06a430c826b0222010c0ca8197231e052a127c1dd21ed092e6b08d2d1672303c6258f8318b10916117819b833604fa02ac29b00aa39ac34387088337076c0cd4243832a065c07381271cbd09060c6939103c208f60348190835b18ac22a84c28337066c55886c1035908be034803d00db365c0368c8f0d7e0a8c6e7420d8dde046a0f8c59d0b3e07c20f6c5d5031906060c081bc83bb23b471e9112839f174415341b783da050647681dc80f701ec11792d680f714a42928161009e149403d85250a520502016c02d1869056603c823c820f09046c740498092063205ac849022d028605a8bc480930adc9818c07048603ac16282bf03ca109c210804f0142088c5588a8f0bee44fc20a80490cde2a4c0e98c35154a056408388ff039e083417a8a91036e1b4c2c58701211d090e603804f05960794550424183fa360211ec4e5098508e614f818c846b18640c641218a920e748ca812084630e8c08c42078d3a0302034c18d10c601a495d419da29a0452034c18d10c601a4290861880d306740c68863046a0b9c16d803d046206341418bf9033a0634431823505ce0b6c01e82070be601a41a482318e1e30f437886e702ba44e44158c3a840f081c0468b30840f30d411a83fb033a0634431803d056e17bc1038c3318762ef431f86bf0c3230f428186f12991081e0c6865f01e106760c68235007a202c44b81a90c7a081c1188bf917ce2cc40ce8c35187a1b645de423585b62f4a119d295031908c647b818c82cb17cc2e7861502ca489a076c2e701da279a117c2e701da4b0c0b0412386964f8409191a881db0634118822f06b20b741738e151da61d7c432840b291a055c0764231845e2a6c0ec8b30845f0b9c0c6886502df17540b7422b9cb25362042c40f010908a61ee8468844f391c4b74223844629d2112c1e516e5080e2f982028447269c0ef8a94844307647ad421b855e2f32108c5cf1d9104d66d98da51a5a2de434c8d48814f128c09a80a717c1080e2bc859f28ae25ba028c5a100a107ee78187f883db429c71e90ae83bb4204851414182820582090c47f024107462418c16838b0efc0f6403b883a00ea041c65f0105038e37780e282cf050c0b341bd883a01ca0dcc1870f2d0236046818c836700f439d41a987ce06320d3c0a51f0d06860078b1e820736546cc869116e503d69c480e6819319447e140a9982e0714904810280d306346778b21109201a43dc946912de4be407c8e4700b6402c8e987dd0c7a4b0c7df406980d2063203bc7a11fa901a62fc87b9109202a419880f5019201dc03440c98f72212405483310a7a03d40648ea50a590646175803d05e102a634183a5075e02a41c9833a81531a0c1d283af0a7a2c8442487b903220cfc05487e48323212419787dd01ea19dc90340cd858e0b045d940c99642) (ReplayFast.packedGroup 6 0x22e40c8929303f202844f34127831a48942d585a30c2a218c00289750b621fb41e09219076a2f9c09b8175261628340c8929309e2080203bcea30d121e4a01cc18d0b560f042da85b10b461854035852700f6326c00287f30fe20ed43f683bb10c638dc0ca8197024e00e402d920b0fc6050c1368077211e1b84490846f06e606240ba930b1172064494981f913ce2ac40f28bb682871fc400283bf076a1fb40ab8f090f4e00c413b862908fa534c79981768073065c0ca812701b63a8c01c833d02ad04ee7c985651f9d04e60e981378446088411289be82671b8c32686550fc5036e25a80da825b07cc0c641298d02049623c811d80120472091c311018e428a08bc009023104260048108822b057c85741118e1e1b9c09f81831fad03ae0c680eb0375043e7b484788217057c18890fa81130e540b0808910c6065c0ca80831931042601a811a815b42dc0e890ac814708b409d82aa813714ac0c6409780120492044c0ed26190136026818c80a702b4044404d80a6026c0264053831a07cc2fb85d500a6059c97791430146025c49282d4810f021c3188474819b03346034101977607f45df409b8012148404d40df8cee06343538895264600bc02540dd8a4e063206cc0090235035e0ee824f2102439a068c1df00d9033e8568e3d216d02c61d290dc814f42a471e90b0813f42cc71e90aa812b0c44821408d818e0c4487740858622031c87140818be615b403580651db501ae414860f1185012e1c28117112100ee00485d506e202c438a8081007601ac6569087009501ae2ea93d30012217400582170f76037c10584750381012e03580b100760234040804b03aa00ea025cb3518522fac6268bd7079e012a01dc03b1b21020601d919b1b2100ee01d85211b9a01ac1fc80b1106600ec29085d506e202041af94cf013e02146fa8d2b0b9604dc1bf81f71ab9021638a8244810300ec290852701621c542ea83710012310c04286e7013e091404090a8810b00ec293852101621c542ea8371001221543dd8475013e02a2035c53f1bed00ee29f8df70baa0dc405880850e2a533c035803b1b9a17541b880b10e2a0214a67806b00760252035c0850dd6169c035409f858e32b2042c009010a026e055811a810b14fc0428dcd1bee025630c88551bea17541b880b10e2a186442a86e70a7e4a5c28688870bca20a40048443130e452c40b86ed02721f6c0df4085816214fc2ea83710012310c04a8dcd0e2a07fc0fe8085214a215416386e7130a43ca04ac715196a380c6ea82c710661b040ff90c1217621543734085a1ea109c852408183fa37aa034c96f0319016631e818c807b51a40c6403b81560a5200ac63f031900260c680090a4200f415b80dd0c32079c4148015296200ec04280950102042c04d809f02460e4c0d48195032e04cc0a2805b00b202ec34687d5111e411415a86ed00d2521c4cc899d114221ec05380cf0e7a2a82067c03d15622a8c35f8aa080d301a40e48c12814f01a401e8feb03b606c42e68d96813f00ec11e4095807601a40c8818d0a42045425f80d70b6d02161208b308077063429092aa802b063400485210c32217c0c680090ba214849688069002a06840c8803b020202ac0a18f031f1d00ee00a818d0a4218642e892d1010a11340c68015286216ac2d685d10a424b440d08069032200f430c885507de00ec7c781bd1b2e0374120809f051202543ed8129032d02560de8069031a186442a8d971052090405d805b0312049c0cb837d0129027e414819506fa0e3404ac0a70269021625894d90972016c02ec7db032900ee14882991e060f0c45f812d031d00560c685d10a424b4404a81bd01a10026034818d0076021400a800900ba149c295810f03223e940de809f01b2040c98080ce8207036c99c80f681b301a40c8818d045e0d6c06c82d10086036a06cc40f019e036c22f825101b1033e89d929d0992461204fc00f08ee036c01c816280bb0634004801500d24e441c68191081e017408a80d301ae3d5c121405d831a00f4085914d048602ec0ca819723721bac1b0805d104d002600a818d048201a401e82b70d1a027c30c88290ece064420780cf02160a0c1c687cf10aa3e941478195032e0c3c1f786e7037a00c40ab822f0dd600242d58369056a1bb408140cf80d2063404f86190ece064400a840f031a18641c687cf06ee0c3c08a8fa5032e033c781803929b1033e01e818d0c321d9c42a86e7071a103c3e7830f022a3e940cb88791e0606f40a88170813f00540c68069007a149c295810f0896064420782831f4a0e3404f8895032a0a3c15a821d03561a9c3278c9906da20a41f7822f005200241b44015831a01a401e81f7002a3dbc8c784d725de05b41d3814927220e340c886e7192a3c0c7d281150a4e47cc0fd4015831a07dc00a852701ce02ec7b7876b022a4bbc9d681491cb500560c685d5033e01a462180e701b60444295810f2602135c0c883a7074a0ea41d682b520164a7400a85f304321212042c03b070e0634a588195032e45940bf817b010a06749da818d0c324aa40a2814f007a02ec06787670cfa08dc0dc81090456052a0cec197007a0634293852b0682132406d80cf035204240a54085870e06340ca817f22ca01a40ce85270a560d0426480db089602140c8419d870e06340cb814f22ca))) (q (ReplayFast.packedGroup 6 0x31c84a911d21da011428a9027013a41dc00f912100c2131427580010d56191490b82470e321e0a030c09100fa0024296401f803e01ec03b80ff00c2220c8eb9217000213ac3058096813b19e404880c7062243b47d08677029e477473a834b09c60f8c0bb809d02fe1f6c2a98196813b058c180409781421f6c0cb40918a2e19e4063910e80fb1d9c3b4823480eb019c0f78199014101c60e687230e3a444a02cc0fb0469013602c84670099016602c848708ca439202cd0f11c7a442a026d08111da438a021c1ef03d60552020c7db046900de061807502310016007845d03de05f40c78015002e00dc980809b1ed204e40328005012e010432480b2808301040e3400583de00dc00b817d031e005408e9347000a3da4032813903da067c007845d032a05b42b0804d0efa4d2c021404d885a003420d4043838e00dc04d804180b20572019c015006e026c019847902720754020801d032205740e3403780120132019c033002a07bc004809b08f218bc00e809102e605e42b78043013a07ac01e803700e2044c2388159034a01aa038c0b700e201f4035403780122fec06980b7020a01aa019c01500124774073809b260211e4314801d0412081401980370226035431980a2808705e40b9801500b60024021809b01624c0423c8629003a0824102803302260354051c0a31f71010e0048042816307bc04d84790c52007422d81c7013a02c40e381750173056c09d40b180b201b204ec0091ea9024604880150012063c01a809d10de026c0e384790d0a06ec02f803104e6087c0ae409182fa063c01a8f6880db066c0364087806a00540c78195013a0e4c23a862f0c6211dc0b6800f002e00240988f4502ae4d1c0cf81ed027200140439405022207240484035802a063c0ca809d0162071c04d8009029a054c0b28477026206f48a68025028600d2058c86f02ca22f204ec0150012046408d80e700ae01d48dc820c80bf03f40ab81ef025615ea026c12700870834073403b9f8a062422e812b037100ae07b872f0e3a031c88a4015802a010c06d40158056036c8ee80bb013600540cb886f0c16459407b815d001209cc05881a701d206f401ac0bd1b2d005601580db23ba02ec04d80090076038c0f5804d105201dc0e480150006040c07b8e6302a2116401a92191dc63a7c8f586e102261bdc07785370d620e940de82ad1f7206346ca40158012038c0f5821323ba026c35c8273021a4e0c01a80990cb606b400a818f0aa64ad40e283ab0541005600486b90162051c139809906fa062c7d88e231f1a06f400a8d97013a04d2026c03b009a002406d80e3029600f40818013001e398c1c68188809b002406d803b01c6051408885a723ba02ec04d86b904e602c40869383006a026432d89690372033c215818b00be21cc3ee403b8012050c05d809b0dce03dc015806d011603040cd402b8176026c06d8139009a34740c892a3008205340fb94592706370401d81970cb603dc1be8239027e00ac05c801510521a640d741d58492463a067d1b90371029e327802f0fc1027e04f80a70e32033a0e9c0d70e621cbc0e7d1171c7a43ea0e5cc07039300240a1418d840e0632040c081031901ae035818c8097012c0c641c1a7de063201dc03b031905960b2818c8087010c0c6416f82de06320dfc203031906ee113818c837308440c641b1839e063205ac0b50319020e041818c835719ac0c641a99eb20632028c051031903e607c818c834306fc0c6419d83c6063203fc07f0319030e061818c8323310c0c6417f993606320bdd08703190196032818c82ef1dfc0c6417591e606320b8c765031905b626e818c82cf134c0c64163869a06320b0c49d0319002e005818c829f3ffc0c6414ba35606320a4d2d10319051e985818c828b231c0c64143a606063209dd2b3031904e69c7818c825b4c8c0c64127a5a60632090d2c3031904462fa818c81f7217c0c640f38a420632075c51f03190346424818c814318540c640938c26063203dc60f031901de306818c80cf17440c6404793f6007600e80251d3d00e63578214804706342e787b2801b51740c64005831a16ac2d186150b6a0f042d88c9b00d601ec2938023000a00343df8039076a4c2c3f687ef0222218c3f7870f0fda1b9c17784f11e823cf40688ece807306341da85b5078216c42d585a30c2a01ac03d85270fe60efc3f887ef27e60aac158896924d5008e0c685a3000a16d41e085b10b5618540358527007d00360c685ab0b4618542da83c10b62326c035807b0a4e00140068023007e168c3f687bf0dce05747b08e731e7a108407d89e0804704b4179400d81d6279a002c039031a16ac1e085b50b62168c30a806b071a1fcc3f883951c6e1f5c3e8839300ee062c5f380230aee30d409d800d000a16d42d585a30b624df474b83191f3d0036079800d0de9008e0c6852700f61fcc3f784a70126468c0508491008e25e44a7895523ae0de4756804900461c2c46087108047008c8ff8067047601141798efc81433ddc0908fca80ef0e540c685ab0b4618541e085b50b6201ac29385ab076a04e201cc18d0b560f042da85b10b461854035852700f6326c01c818d244a1fc43f98e370b56168c30a88630b621fb41e09219000a0ed41dd8195032e051c09387c91d461e4c03b805b08de0dcc0c481752616) (q (ReplayFast.packedGroup 6 0x1c9c01e911480670374079800b08b600640e7802f81ba03cc005845b0276026c004802f0d72006400e802500be0034056872300850096079809b1dc600949ad402f81ba00bc0e3813b0e5e03740048031028100be09d80dd001200bc38b872f00b900be06e81c6801704ec00180f301360374004803312d200bc01a8039007e0134005805b00be012a02dc03f2262016c896400b8cb2195400584370dcd0136004813b013600cc4b48035007200fc01780f301ba013402f805b218a44b441090f9084e041a02fc7370e3e432c410805d91da42aa02dc727218e430c4088821214e374c0fe8df0809b002409d809b006625a401a8039007e18a406e804b2262208400681ce8097002409d809b006625a401a8039007e18a406e804b0e46433c410800d0159012e004813b013600cc4b48035007200fc31480dd227220840068043a20e074488f403f807e010c38b872f21a1010e01f91330e3a432201fc7190e621cac862403981e600240018e8d0c9a00d432781c1017200240a1864d006a193c0e080dd0012000c74686530ca200cc09d80f3094642248819035219e08fc0804035813600cc4b486290276000c07980dd00120064006803500863a3410f8055027603cc0ad402f813600cc4b48629027603cc06e8009005e00e400c800d007e010e06b81b70e3a1cbc038803d9c7a43e201cc0dd013600bc0198969027603cc004803d03ea00e201fc821006900f6314800c806718ac314809b022200cc068804b104a0e9401e8187242500f604d803301a2012c3b080030012044441283b1074a09d401e80dd005e04ec07986e7007100f6315862901e603740048345227611e42c68080807300d40e9809e806b482401580a8806700c4019809b112202d401780da806703cc06e920908ba003c80580148063000c06e81288047031c08a400d80060374092400583de07ac29b803e8007026c06e8009007a000c08881ef00ee00149c48123011a109c00680231b2a1cc43938055238601ba011c0dd000601dc01e81ef000a4e2404680090246026c0e1813b02c2005e393806e801b0374001803d03de00149c48077011a0024091867700de1c9c09d4005800601dc0f7803d01e6026c06e80090052036c0858475003a00140e34003800601ec0f581ed007a03740068017030a023200bc003001a07ac2d185a10b3e00f406e8009004600c409d801702461cc402a4017a3a224e400b818f02f606d2018c003001a07ac0f680dd030a008c01e809b01ba00240918055084e1cc46ca4023801a061c079809b01ba34ea006c07b03d607b40c3803d01e6026c06e80db0216003400e86e708ea11e402d818f1ed20e4c0d3400d81ba00f40e3800900520016398813a8007000c0ac862f0c5600f404d80dd000a1a9c06d400580a2056431780f3001200e403c80dd020a11d402d82530f9e065401a80048007037401980a10fb6000c49c81948007000c011803301421f6c0cc821f001a04ac01e80dd0012048c02a804d01361bb402e806301e61c740cb8031032a010c08680f30136037458681db030604f40bc8099011e06040788f3a80bb03cc04d800903c206544188449284601b2026c0dd007a04b403740438272022a019c023000600f407980dd01b6010c29b856f032a00161c980050065010e01e80db01e60374264827b010d008e07980dd00320282001c0dd001200fc00186b901ba00fc0cf803d021a03cc04d80090142066402680db00464534021402380120ef406e83ab033e06cc052827100b6065453d846d004603f2026c0a101ba00fc0cc83c1077a068c1d5819f07660ee40d2803d021a03cc04d80090fb61f540cb8559006206d40c280bf1f9a05ac09191cf01960aaca7f8bdb041e301a021c02901b64c048058bfb29fe03345ed403f80d6028201ec0dd01e614540048015270618ac0ac86291b8247743778479117a07bc01e853700d6067c1d583bd04e2453200ac0f301ba005200cc0fb003100a60af8311214d006610f8e9f0052065c305801901ce01843e784751272067200cc0190a5900a600c87db0a5a02ec073803f1f01006610f88290052013403d805f00321f6c00a4019843e166c02686b90012000c03b803900d6017400c80430a8220a4014807b00be065c2a9807c8087013435c8009000620a4014821f00f6017c0218f8100fb34ec06d401980ee006409794cd00d501764148029043e013403d805f00ee1ae400480030b3600e4035812b00fa15040c7805d0aa6193406d405d831e3f0c02e80da80fb20a4014821f009a01ec02f86b90012000c021857d1f021f3c06d405f8d72002400186e702723a7c23a84790072010c007805b0ae206540c7839300bd013610f80091d3e3d1c042807d00990216084933880fb087c69d40618a2e021201fc127117a03d2000c009000201f4179803f003f2a6c60381e513cd000603e8233072a066433c80f900c2059c000867d0cee18bc004852d003e0244389840909a204ca048c199001208cc29681b102de0bb40728229012230d200fc1b100ce065c0ca800902de014461a84ff06a6007c7f08229012101be188806e8123024459e87ab165502460488a8f03b2276a048c9e7018a076404a80af1541018603e8199072a3264022d3fb032d007e00482ed05a610248be4001812219f433b86790622) (ReplayFast.packedGroup 5 0x18001000e001454d40078002013a001c00313cd00160f28c06800700040048003000a030c0078119046a00dc00680e70176200402b801b0016001c1c987d1039601cc0b9819c801700140048003001a00dc08c80bb00ae01fc11a800f23721f5c0d44001872a066400580010026005a005c3950021000600a800b03320e540a180a7032e065404180010d4d005600a84ab0465005633d801308f60c1a009c39500ea06540cb800f001608cc041852c8023065c0418194801f00240d08004801b0014001800900820682003c00303da02ac0a48006801704840058c3500b20054075801d27aa0044001920902e2003c07087690eb6477428a827300260324328800b271200340b481930fa6014a006c7690e9e000c00c800d003e20b45e6401f8f462f34207811e803b002c02c801527121da40918003088900663b48142802b002c07d8015002f1f943f3913b008a036a00ac00b00b2000c0168395003d003633e821a801707bc07d8145001a07bc07d806503560484002800b13a221bc044818f02f24902005c0fb024201a400a800b0329005600a80db01f604840be801c802b07bc07d8065024200543e9818501f1005602c81210ed2050c0f780fb00ca3dfc00a400d809203ec03481ef028a00340be8121002e006400ec479237e18c431481f10726009a00cc00d03de048407d814502f201940d58005015203b409b401781f608d40f7814500ca06ac09081850ed202a200ac005026d00360ca80fb0242002e1c981ef00ca05140df81bb031e1ef408740079cb64eb2002c00300120464003800301b2002c00280bb046a0024006400b83d6019c3774007800608d400580030012001c006c7db0041002e00180e6800f000c08b40058006002404981ef0461000e09d800301e603740048113002a001c0028123002e006401740058016000c07980dd0012003409880b70c5e393c0024007802a04ec06e8009000e18a43288657001a0072003c0150012002c09d80f301ba3f0c22f8011001e001c08294cd00a241e43ea801d8056008a003c00300120374079845f001e001c7e1800b027600140cb818f01820e3401d40158136037401880df0029002e04d80dd003a037c005809b01e60374023801c802f005c046400b803a009406e80f30016116c09d8029005f015438e806e80530374079800b08b600240914025800600241328112803b0374079800b08b600240148025003a00bc06e80f30016116c09d8031038e1c7418890f8804b0374079800b03ad007606e80f30016116c04d8009003a009400681b6804b026c079801d001a002c012802f01ba03cc22d813b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40514 : (runProg 6 (evenMask 217) (s40514,get4 s40514 0) p40514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h4 h16 h20 h39 h44 h68 h80 h84 h103 h108 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u16 (R u4 Z583 4) 16) 44)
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
  have u76 := (R (R (R (R (R Z4944 u12 12) u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s40514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3195,Z6895,(R u1 Z3 1)⟩,⟨Z928,Z4806,Z928,Z928⟩,⟨(R u29 Z1567 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2444 16),Z5841,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z247,Z3351,Z7544,Z247⟩,⟨Z1158,Z5066,Z1158,Z1158⟩,⟨(R u44 Z1820 44),Z5453,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z6178,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u4 Z365 4),Z3613,Z7761,(R u4 Z365 4)⟩,⟨(R u93 Z1287 93),Z5161,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5571,Z1976,Z1976⟩,⟨Z2820,Z6410,Z2820,Z2820⟩⟩,⟨⟨Z551,Z3861,Z551,Z551⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5269 u39 39) u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u44 Z2243 44),(R (R Z5717 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2946,Z6558,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3259,Z6995,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z984 u81 81) u84 84),Z4829,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u16 Z1623 16),(R (R Z5380 u20 20) u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2492 49),Z6046,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z283,Z3452,Z7642,Z283⟩,⟨Z1187,(R (R Z5084 u20 20) u84 84),Z1187,Z1187⟩,⟨(R u44 (R u4 Z1836 4) 44),Z5475,(R u44 (R u4 Z1836 4) 44),(R u44 (R u4 Z1836 4) 44)⟩,⟨(R u124 Z2665 124),Z6214,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z415 1),Z3649,Z7796,(R u1 Z415 1)⟩,⟨Z1335,Z5188,Z1335,Z1335⟩,⟨Z2071,Z5618,Z2071,Z2071⟩,⟨Z2846,Z6444,Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3886,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5296,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z5736,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2987 124),Z6594,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u124 Z3291 124),Z7117,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,Z4854,Z1108,Z1108⟩,⟨Z1729,(R (R Z5398 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6082,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z299,Z3498,Z7666,Z299⟩,⟨Z1210,(R (R Z5107 u39 39) u103 103),Z1210,Z1210⟩,⟨(R u109 Z1917 109),Z5504,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2750,Z6260,Z2750,Z2750⟩⟩,⟨⟨(R Z485 u12 12),Z3741,Z7850,(R Z485 u12 12)⟩,⟨Z1357,(R (R Z5214 u39 39) u103 103),Z1357,Z1357⟩,⟨(R Z2133 u97 97),Z5654,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2864,Z6480,Z2864,Z2864⟩⟩,⟨⟨Z724,Z4769,Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2332 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3035 124),Z6654,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z162 4) u12 12) u20 20),(R u124 Z3308 124),Z7390,(R (R (R u4 Z162 4) u12 12) u20 20)⟩,⟨Z1133,(R (R Z4879 u39 39) u103 103),Z1133,Z1133⟩,⟨(R Z1762 u97 97),Z5422,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2575,Z6130,Z2575,Z2575⟩⟩,⟨⟨(R Z348 u103 103),Z3550,Z7729,(R Z348 u103 103)⟩,⟨Z1241,Z5137,Z1241,Z1241⟩,⟨Z1950,Z5538,Z1950,Z1950⟩,⟨Z2781,Z6370,Z2781,Z2781⟩⟩,⟨⟨Z530,Z3823,Z530,Z530⟩,⟨Z1391,Z5243,Z1391,Z1391⟩,⟨(R Z2188 u108 108),(R (R Z5683 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2881,Z6516,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4788 u20 20) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1530 93),(R (R Z5341 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),Z5806,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6683,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3207,Z6947,(R u1 Z9 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z4814,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5852,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z262,Z3357,Z7560,Z262⟩,⟨Z1167,Z5071,Z1167,Z1167⟩,⟨Z1824,Z5457,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6186,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u4 Z372 4),Z3619,Z7767,(R u4 Z372 4)⟩,⟨(R Z1304 u81 81),(R (R Z5166 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2044,Z5583,Z2044,Z2044⟩,⟨(R Z2834 u103 103),Z6418,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z564,Z3874,Z564,Z564⟩,⟨(R u124 Z1443 124),Z5278,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5721,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z2965,Z6566,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3264,Z7011,(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4836,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1628,(R (R Z5384 u20 20) u84 84),Z1628,Z1628⟩,⟨(R u113 Z2506 113),Z6054,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3460,Z7647,Z287⟩,⟨Z1194,Z5090,Z1194,Z1194⟩,⟨Z1847,Z5480,Z1847,Z1847⟩,⟨Z2681,Z6226,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),Z3677,Z7810,(R u65 Z440 65)⟩,⟨Z1343,(R (R Z5194 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2075,(R (R Z5625 u39 39) u103 103),Z2075,Z2075⟩,⟨Z2850,Z6452,Z2850,Z2850⟩⟩,⟨⟨(R u16 Z682 16),Z4753,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),Z5302,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),Z5742,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6608,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3296 124),Z7207,(R u1 Z99 1)⟩,⟨Z1116,Z4859,Z1116,Z1116⟩,⟨(R Z1735 u33 33),(R (R Z5403 u20 20) u84 84),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2531 49),Z6090,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z321,Z3505,Z7677,Z321⟩,⟨Z1217,Z5113,Z1217,Z1217⟩,⟨Z1928,Z5520,Z1928,Z1928⟩,⟨Z2762,Z6274,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z496 76),Z3767,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1362,Z5221,Z1362,Z1362⟩,⟨(R u44 Z2150 44),Z5659,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2868,Z6488,Z2868,Z2868⟩⟩,⟨⟨Z750,Z4773,Z750,Z750⟩,⟨(R u29 Z1502 29),(R (R Z5326 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z5772,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3079 124),Z6662,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u12 12) u20 20),Z3317,Z7514,(R (R (R u4 Z166 4) u12 12) u20 20)⟩,⟨Z1138,Z4887,Z1138,Z1138⟩,⟨(R (R Z1787 u33 33) u39 39),Z5430,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2579 49),Z6138,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3572,Z7737,(R Z352 u103 103)⟩,⟨(R Z1248 u84 84),Z5141,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1960,(R (R Z5551 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2785,Z6382,Z2785,Z2785⟩⟩,⟨⟨(R Z536 u12 12),Z3829,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1400,(R (R Z5250 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u44 Z2199 44),Z5692,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2885,Z6530,Z2885,Z2885⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4792 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z5816,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6692,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3216,Z6959,(R u65 Z20 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z4818 u39 39) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u108 108),Z5915,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z269,Z3382,Z7597,Z269⟩,⟨Z1177,(R (R Z5075 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u4 Z1828 4),Z5462,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6194,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z395,Z3635,Z7775,Z395⟩,⟨Z1315,(R (R Z5171 u39 39) u103 103),Z1315,Z1315⟩,⟨Z2050,Z5599,Z2050,Z2050⟩,⟨(R Z2838 u103 103),Z6429,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z3878,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u124 Z1452 124),Z5284,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),Z6578,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3272,Z7028,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4842,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1653 u80 80),(R (R Z5389 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6062,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3465,Z7655,Z291⟩,⟨Z1198,(R (R Z5094 u39 39) u103 103),Z1198,Z1198⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5486 u39 39) u103 103),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2714 113),Z6238,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3710,Z7836,Z455⟩,⟨Z1349,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1349,Z1349⟩,⟨(R Z2081 u103 103),(R (R Z5631 u39 39) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2855,Z6460,Z2855,Z2855⟩⟩,⟨⟨Z696,Z4759,Z696,Z696⟩,⟨(R u93 Z1490 93),Z5312,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z5748,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3026 124),Z6616,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3300,Z7333,(R u1 Z104 1)⟩,⟨Z1120,(R (R Z4868 u39 39) u103 103),Z1120,Z1120⟩,⟨Z1752,(R (R Z5408 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6098,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3530,Z7684,Z328⟩,⟨(R Z1226 u20 20),(R (R Z5119 u39 39) u103 103),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1935,Z5528,Z1935,Z1935⟩,⟨Z2771,Z6350,Z2771,Z2771⟩⟩,⟨⟨(R u76 Z500 76),Z3795,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1370,Z5228,Z1370,Z1370⟩,⟨Z2161,Z5666,Z2161,Z2161⟩,⟨Z2873,Z6496,Z2873,Z2873⟩⟩,⟨⟨(R Z772 u80 80),Z4779,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5331 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3085 124),Z6670,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3321,Z7527,(R u1 Z206 1)⟩,⟨Z1143,Z4900,Z1143,Z1143⟩,⟨Z1800,Z5436,Z1800,Z1800⟩,⟨(R u49 Z2589 49),Z6150,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z356,Z3585,Z7742,Z356⟩,⟨(R Z1252 u84 84),Z5146,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1966,(R (R Z5559 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2796,Z6390,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z541 76),Z3847,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1407,Z5259,Z1407,Z1407⟩,⟨Z2232,Z5700,Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R Z802 u12 12) 16),(R (R Z4798 u20 20) u84 84),(R u16 (R Z802 u12 12) 16),(R u16 (R Z802 u12 12) 16)⟩,⟨Z1553,(R (R Z5351 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6698,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3237,Z6976,(R u65 Z28 65)⟩,⟨(R Z962 u17 17),Z4824,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1595 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6034,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z276,Z3417,Z7618,Z276⟩,⟨Z1182,(R (R Z5079 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u44 Z1832 44),Z5466,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6202,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z3642,Z7787,(R (R Z404 u68 68) u80 80)⟩,⟨Z1327,Z5179,Z1327,Z1327⟩,⟨Z2067,Z5607,Z2067,Z2067⟩,⟨Z2842,Z6436,Z2842,Z2842⟩⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,⟨(R u29 Z1469 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2310 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z2983 124),Z6586,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3279,Z7087,(R u65 Z70 65)⟩,⟨(R Z1091 u81 81),Z4849,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2523 49),Z6070,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z295,Z3491,Z7661,Z295⟩,⟨Z1203,Z5101,Z1203,Z1203⟩,⟨(R (R Z1870 u68 68) u108 108),Z5495,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2734,Z6252,Z2734,Z2734⟩⟩,⟨⟨Z478,Z3732,Z7845,Z478⟩,⟨Z1353,(R (R Z5204 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z5642,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,Z6472,Z2859,Z2859⟩⟩,⟨⟨(R Z719 u80 80),Z4764,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z5756,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3031 124),Z6624,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3304,Z7357,(R u65 Z128 65)⟩,⟨Z1127,Z4875,Z1127,Z1127⟩,⟨Z1758,(R (R Z5414 u20 20) u84 84),Z1758,Z1758⟩,⟨(R u113 Z2555 113),Z6120,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z334,Z3540,Z7694,Z334⟩,⟨Z1231,(R (R Z5130 u39 39) u103 103),Z1231,Z1231⟩,⟨Z1940,(R (R Z5534 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2776,Z6362,Z2776,Z2776⟩⟩,⟨⟨Z512,Z3810,Z512,Z512⟩,⟨Z1384,Z5234,Z1384,Z1384⟩,⟨(R Z2183 u108 108),Z5679,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2877,Z6504,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4784 u20 20) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1510 29),(R (R Z5335 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z5800,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3093 124),Z6678,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3328,Z7540,(R u65 Z227 65)⟩,⟨Z1147,Z5060,Z1147,Z1147⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z5446 u39 39) u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z6160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u4 Z360 4),Z3593,Z7755,(R u4 Z360 4)⟩,⟨(R u29 Z1260 29),Z5150,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,(R (R Z5564 u39 39) u103 103),Z1972,Z1972⟩,⟨(R Z2812 u39 39),Z6400,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u76 Z545 76),Z3854,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨(R Z2237 u108 108),(R (R Z5709 u39 39) u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2933 113),Z6550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z4802,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z5830 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3180,Z6708,Z3180,Z3180⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3202,Z6896,(R u1 Z4 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z4809,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z5842,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩⟩,⟨⟨Z255,Z3352,Z7545,Z255⟩,⟨Z1160,Z5067,Z1160,Z1160⟩,⟨Z1821,Z5454,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6180,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u4 Z366 4),Z3614,Z7762,(R u4 Z366 4)⟩,⟨(R u93 Z1292 93),Z5163,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5573,Z2030,Z2030⟩,⟨Z2822,Z6412,Z2822,Z2822⟩⟩,⟨⟨Z554,Z3866,Z554,Z554⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5273,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z5718,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2952,Z6560,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3260,Z7003,(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z4830 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1624,(R (R Z5381 u20 20) u84 84),Z1624,Z1624⟩,⟨(R u49 Z2495 49),Z6048,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z284,Z3455,Z7643,Z284⟩,⟨Z1190,(R (R Z5086 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u4 Z1837 4),Z5476,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2668 124),Z6216,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3651,Z7803,(R u1 Z420 1)⟩,⟨Z1336,Z5189,Z1336,Z1336⟩,⟨Z2072,Z5621,Z2072,Z2072⟩,⟨Z2847,Z6446,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3892,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5297,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),Z5737,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2988 124),Z6596,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3292,Z7133,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1111,Z4855,Z1111,Z1111⟩,⟨Z1730,(R (R Z5399 u20 20) u84 84),Z1730,Z1730⟩,⟨(R u49 Z2528 49),Z6084,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3500,Z7673,Z300⟩,⟨Z1211,Z5108,Z1211,Z1211⟩,⟨(R (R Z1920 u97 97) u103 103),Z5505,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2754,Z6262,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z486 76),Z3756,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨Z2136,(R (R Z5655 u39 39) u103 103),Z2136,Z2136⟩,⟨Z2865,Z6482,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z729 16),Z4770,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3037,Z6656,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R u4 Z163 4) u12 12),(R u124 Z3309 124),Z7493,(R (R u4 Z163 4) u12 12)⟩,⟨Z1134,(R (R Z4881 u39 39) u103 103),Z1134,Z1134⟩,⟨(R Z1763 u97 97),(R (R Z5423 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2576 49),Z6132,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3564,Z7733,(R Z349 u103 103)⟩,⟨Z1242,Z5138,Z1242,Z1242⟩,⟨Z1951,Z5540,Z1951,Z1951⟩,⟨Z2782,Z6372,Z2782,Z2782⟩⟩,⟨⟨Z531,Z3825,Z531,Z531⟩,⟨Z1394,Z5245,Z1394,Z1394⟩,⟨Z2189,(R (R Z5685 u39 39) u103 103),Z2189,Z2189⟩,⟨Z2882,Z6518,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4789 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1531 93),(R (R Z5342 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2381,Z5807,Z2381,Z2381⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6684,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3208,Z6951,(R u1 Z12 1)⟩,⟨(R Z934 u81 81),Z4815,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1582 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u16 Z2455 16),Z5858,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z263,Z3359,Z7592,Z263⟩,⟨Z1169,Z5072,Z1169,Z1169⟩,⟨(R u4 Z1825 4),Z5458,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2626,Z6188,Z2626,Z2626⟩⟩,⟨⟨Z382,Z3620,Z7770,Z382⟩,⟨Z1307,(R (R Z5167 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2045,Z5586,Z2045,Z2045⟩,⟨Z2835,Z6420,Z2835,Z2835⟩⟩,⟨⟨(R u76 Z594 76),Z3875,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1445 76),Z5279,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z5723,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R Z2967 u60 60),Z6568,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3266,Z7015,(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),Z4838,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1637,(R (R Z5385 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u113 Z2507 113),Z6056,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z288,Z3462,Z7648,Z288⟩,⟨Z1195,Z5091,Z1195,Z1195⟩,⟨Z1850,(R (R Z5481 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z6228,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3691,Z7811,(R u65 Z441 65)⟩,⟨Z1344,(R (R Z5196 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2076,(R (R Z5626 u39 39) u103 103),Z2076,Z2076⟩,⟨Z2851,Z6454,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z685 16),Z4755,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u93 Z1487 93),Z5305,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z5743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6610,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3297 124),Z7233,(R u1 Z101 1)⟩,⟨Z1117,(R (R Z4860 u39 39) u103 103),Z1117,Z1117⟩,⟨(R Z1736 u33 33),(R (R Z5404 u20 20) u84 84),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2532 49),Z6092,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3506,Z7678,(R Z322 u39 39)⟩,⟨Z1221,Z5114,Z1221,Z1221⟩,⟨Z1930,Z5521,Z1930,Z1930⟩,⟨Z2764,Z6278,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z497 76),Z3773,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1365,Z5223,Z1365,Z1365⟩,⟨(R u44 Z2151 44),Z5661,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2869,Z6489,Z2869,Z2869⟩⟩,⟨⟨Z767,Z4775,Z767,Z767⟩,⟨(R u29 Z1503 29),(R (R Z5327 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R (R Z5789 u39 39) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3080 124),Z6664,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u12 12) u20 20),Z3318,Z7522,(R (R (R u4 Z167 4) u12 12) u20 20)⟩,⟨Z1139,Z4888,Z1139,Z1139⟩,⟨(R (R Z1788 u33 33) u39 39),Z5432,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),Z6140,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z353,Z3575,Z7738,Z353⟩,⟨(R Z1249 u84 84),Z5142,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1962,Z5553,Z1962,Z1962⟩,⟨Z2786,Z6384,Z2786,Z2786⟩⟩,⟨⟨(R Z537 u12 12),Z3830,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1402,Z5251,Z1402,Z1402⟩,⟨Z2209,Z5694,Z2209,Z2209⟩,⟨Z2886,Z6532,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4794 u20 20) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1535 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R (R Z5817 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6694,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3233,Z6972,(R u65 Z21 65)⟩,⟨(R (R Z958 u17 17) u20 20),Z4819,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5935,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z270,Z3385,Z7599,Z270⟩,⟨Z1179,(R (R Z5076 u20 20) u84 84),Z1179,Z1179⟩,⟨(R u44 Z1829 44),Z5463,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2651 u20 20),Z6196,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z3637,Z7782,(R (R Z400 u68 68) u80 80)⟩,⟨Z1321,Z5174,Z1321,Z1321⟩,⟨(R Z2053 u39 39),(R (R Z5600 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2839 u103 103),Z6430,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3879,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R (R Z5285 u39 39) u103 103),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u45 Z2303 45),(R (R Z5727 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2975 124),Z6580,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3273,Z7029,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4845,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1654,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1654,Z1654⟩,⟨(R u113 Z2515 113),Z6064,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z292,Z3471,Z7656,Z292⟩,⟨Z1199,Z5095,Z1199,Z1199⟩,⟨(R Z1867 u68 68),(R (R Z5487 u39 39) u103 103),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2719 113),Z6242,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3725,Z7839,Z459⟩,⟨Z1350,(R (R Z5201 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2082,Z5637,Z2082,Z2082⟩,⟨Z2856,Z6462,Z2856,Z2856⟩⟩,⟨⟨Z714,(R (R Z4760 u39 39) u103 103),Z714,Z714⟩,⟨(R u93 Z1491 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z5749,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3028 124),Z6618,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3301 124),Z7334,(R u65 Z125 65)⟩,⟨Z1121,Z4869,Z1121,Z1121⟩,⟨Z1753,(R (R Z5410 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6102,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z329,Z3531,Z7688,Z329⟩,⟨(R Z1227 u20 20),Z5126,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1936,Z5530,Z1936,Z1936⟩,⟨Z2773,Z6354,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z501 76),Z3797,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨Z2171,(R (R Z5672 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2874,Z6498,Z2874,Z2874⟩⟩,⟨⟨(R Z773 u80 80),Z4780,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3087 124),Z6672,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3324,Z7530,(R u1 Z207 1)⟩,⟨Z1144,Z4903,Z1144,Z1144⟩,⟨Z1801,Z5439,Z1801,Z1801⟩,⟨(R u49 Z2590 49),Z6152,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z357,Z3586,Z7743,Z357⟩,⟨(R Z1253 u84 84),Z5147,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1967,(R (R Z5560 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2805,Z6392,Z2805,Z2805⟩⟩,⟨⟨(R u76 Z542 76),Z3848,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1408,(R (R Z5260 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2233,Z5703,Z2233,Z2233⟩,⟨(R u113 Z2921 113),Z6540,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4799,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u29 Z1554 29),(R (R Z5352 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6700,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3242,Z6977,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z979,Z4825,Z979,Z979⟩,⟨Z1604,(R (R Z5376 u20 20) u84 84),Z1604,Z1604⟩,⟨(R (R Z2487 u80 80) u108 108),Z6036,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z277,Z3422,Z7625,Z277⟩,⟨Z1183,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z1183,Z1183⟩,⟨(R u44 (R u4 Z1833 4) 44),Z5467,(R u44 (R u4 Z1833 4) 44),(R u44 (R u4 Z1833 4) 44)⟩,⟨(R u124 Z2659 124),Z6204,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),Z3644,Z7789,(R (R Z405 u68 68) u80 80)⟩,⟨Z1330,Z5181,Z1330,Z1330⟩,⟨Z2068,Z5608,Z2068,Z2068⟩,⟨Z2843,Z6438,Z2843,Z2843⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3883,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z5290 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z5732,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z2984 124),Z6588,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3280,Z7110,(R u65 Z71 65)⟩,⟨Z1095,Z4850,Z1095,Z1095⟩,⟨(R Z1658 u80 80),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2524 49),Z6072,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z296,Z3493,Z7662,Z296⟩,⟨Z1204,Z5103,Z1204,Z1204⟩,⟨(R u45 Z1879 45),Z5497,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,Z6254,Z2742,Z2742⟩⟩,⟨⟨(R Z480 u12 12),Z3733,Z7846,(R Z480 u12 12)⟩,⟨Z1354,(R (R Z5206 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5648,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2860,Z6474,Z2860,Z2860⟩⟩,⟨⟨(R Z720 u80 80),Z4766,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2329,Z5759,Z2329,Z2329⟩,⟨(R u124 Z3032 124),Z6625,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3305,Z7361,(R u65 Z129 65)⟩,⟨Z1128,(R (R Z4876 u39 39) u103 103),Z1128,Z1128⟩,⟨(R Z1759 u97 97),(R (R Z5417 u20 20) u84 84),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2556 113),Z6122,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z340,Z3545,Z7696,Z340⟩,⟨Z1235,Z5131,Z1235,Z1235⟩,⟨Z1943,Z5535,Z1943,Z1943⟩,⟨Z2777,Z6364,Z2777,Z2777⟩⟩,⟨⟨Z524,Z3811,Z524,Z524⟩,⟨Z1385,Z5236,Z1385,Z1385⟩,⟨(R Z2184 u108 108),(R (R Z5680 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2878,Z6510,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4785 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R (R Z5336 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z5801,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3096 124),Z6680,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3335,Z7541,(R u65 Z232 65)⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨(R Z1815 u97 97),Z5448,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2604 113),Z6162,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3594,Z7758,(R u16 Z361 16)⟩,⟨(R u29 Z1261 29),Z5156,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1973,(R (R Z5565 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2815,Z6402,Z2815,Z2815⟩⟩,⟨⟨(R u76 Z546 76),Z3855,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1412,Z5266,Z1412,Z1412⟩,⟨(R Z2238 u108 108),Z5710,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z4803,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),(R (R Z5358 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z5833 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3181,Z6710,Z3181,Z3181⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3205,Z6897,(R u1 Z5 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z4811,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1569 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 Z2452 44),Z5848,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨Z256,Z3353,Z7552,Z256⟩,⟨Z1161,Z5068,Z1161,Z1161⟩,⟨(R u4 Z1822 4),Z5455,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u113 Z2615 113),Z6182,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u16 (R u4 Z370 4) 16),Z3615,Z7763,(R u16 (R u4 Z370 4) 16)⟩,⟨(R u93 Z1293 93),Z5164,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,Z5575,Z2042,Z2042⟩,⟨Z2828,Z6414,Z2828,Z2828⟩⟩,⟨⟨Z555,Z3868,Z555,Z555⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5275,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u44 Z2247 44),Z5719,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2953,Z6562,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3261,Z7004,(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z986 u81 81) u84 84),Z4831,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u16 Z1625 16),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2496 49),Z6050,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z285,Z3456,Z7644,Z285⟩,⟨Z1192,(R (R Z5087 u20 20) u84 84),Z1192,Z1192⟩,⟨(R u44 (R u4 Z1838 4) 44),Z5477,(R u44 (R u4 Z1838 4) 44),(R u44 (R u4 Z1838 4) 44)⟩,⟨(R u124 Z2671 124),Z6218,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z429,Z3672,Z7804,Z429⟩,⟨Z1341,Z5192,Z1341,Z1341⟩,⟨Z2073,Z5623,Z2073,Z2073⟩,⟨Z2848,Z6448,Z2848,Z2848⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4751,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z5739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z6600,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3293,Z7165,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1112,Z4857,Z1112,Z1112⟩,⟨(R Z1733 u33 33),(R (R Z5401 u20 20) u84 84),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2529 49),Z6086,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z3501,Z7674,Z308⟩,⟨Z1215,Z5109,Z1215,Z1215⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨Z2756,Z6270,Z2756,Z2756⟩⟩,⟨⟨(R u76 Z488 76),Z3763,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1359,Z5218,Z1359,Z1359⟩,⟨(R u44 Z2138 44),Z5656,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2866,Z6484,Z2866,Z2866⟩⟩,⟨⟨(R u16 Z732 16),Z4771,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1500,(R (R Z5323 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,Z6658,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u20 20),Z3310,Z7504,(R (R u4 Z164 4) u20 20)⟩,⟨Z1135,(R (R Z4882 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u49 Z2577 49),Z6134,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3566,Z7735,(R Z350 u103 103)⟩,⟨Z1243,Z5139,Z1243,Z1243⟩,⟨Z1954,Z5541,Z1954,Z1954⟩,⟨Z2783,Z6378,Z2783,Z2783⟩⟩,⟨⟨(R Z533 u12 12),Z3826,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1395,Z5246,Z1395,Z1395⟩,⟨(R u44 Z2197 44),(R (R Z5686 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2883,Z6520,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4790 u20 20) u84 84),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1532 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z5812,Z2382,Z2382⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6688,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3209,Z6953,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z936,Z4816,Z936,Z936⟩,⟨(R u93 Z1583 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2469,Z5859,Z2469,Z2469⟩⟩,⟨⟨Z267,Z3373,Z7593,Z267⟩,⟨Z1172,(R (R Z5073 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u44 Z1826 44),Z5459,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z6190,Z2628,Z2628⟩⟩,⟨⟨Z383,Z3632,Z7771,Z383⟩,⟨Z1309,(R (R Z5168 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2046,(R (R Z5590 u39 39) u103 103),Z2046,Z2046⟩,⟨(R Z2836 u103 103),Z6426,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z3876,(R (R u76 (R Z612 u68 68) 76) u80 80),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5281,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5724,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R Z2968 u60 60),Z6570,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3267,Z7022,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4840,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1639,(R (R Z5386 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z289,Z3463,Z7651,Z289⟩,⟨Z1196,Z5092,Z1196,Z1196⟩,⟨Z1856,(R (R Z5482 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6230,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3696,Z7833,(R u65 Z446 65)⟩,⟨Z1347,(R (R Z5197 u20 20) u84 84),Z1347,Z1347⟩,⟨(R Z2079 u103 103),(R (R Z5628 u39 39) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2852,Z6456,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z686 16),Z4757,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1488 93),Z5308,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z5745,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3020 u60 60),Z6612,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3298,Z7285,(R u1 Z102 1)⟩,⟨Z1118,Z4866,Z1118,Z1118⟩,⟨Z1749,(R (R Z5406 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6094,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3527,Z7680,(R Z323 u39 39)⟩,⟨(R Z1222 u20 20),Z5116,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1931,(R (R Z5524 u39 39) u103 103),Z1931,Z1931⟩,⟨Z2768,Z6282,Z2768,Z2768⟩⟩,⟨⟨(R u76 Z498 76),Z3793,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1368,Z5226,Z1368,Z1368⟩,⟨(R u44 Z2152 44),Z5662,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2871,Z6490,Z2871,Z2871⟩⟩,⟨⟨Z768,(R (R Z4776 u39 39) u103 103),Z768,Z768⟩,⟨(R u29 Z1504 29),(R (R Z5329 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3082 124),Z6666,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨Z194,Z3319,Z7523,Z194⟩,⟨Z1140,Z4896,Z1140,Z1140⟩,⟨(R Z1789 u33 33),Z5434,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2587 49),Z6146,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u4 Z354 4),Z3581,Z7739,(R u4 Z354 4)⟩,⟨(R Z1250 u84 84),Z5143,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1963,Z5555,Z1963,Z1963⟩,⟨Z2787,Z6386,Z2787,Z2787⟩⟩,⟨⟨Z538,Z3842,Z538,Z538⟩,⟨Z1403,Z5256,Z1403,Z1403⟩,⟨Z2229,Z5696,Z2229,Z2229⟩,⟨Z2889,Z6534,Z2889,Z2889⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),(R (R Z4795 u20 20) u84 84),(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R u93 Z1536 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),(R (R Z5819 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6696,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3234,Z6973,(R u65 Z24 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z4821,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5939,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z273,Z3405,Z7603,Z273⟩,⟨Z1180,(R (R Z5077 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1830,Z5464,Z1830,Z1830⟩,⟨(R (R Z2652 u20 20) u60 60),Z6198,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z3639,Z7783,(R (R Z401 u68 68) u80 80)⟩,⟨Z1322,Z5176,Z1322,Z1322⟩,⟨(R Z2055 u39 39),Z5604,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2840,Z6432,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z3880,(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R (R Z5286 u39 39) u103 103),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u45 Z2305 45),(R (R Z5728 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2976 124),Z6582,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3274,Z7030,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4847,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1655 u80 80),(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6066,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z293,Z3488,Z7658,Z293⟩,⟨Z1200,Z5098,Z1200,Z1200⟩,⟨(R (R Z1868 u68 68) u108 108),Z5488,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2720 113),Z6246,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z466,Z3726,Z7843,Z466⟩,⟨Z1351,(R (R Z5202 u20 20) u84 84),Z1351,Z1351⟩,⟨(R u45 Z2084 45),Z5639,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2857,Z6464,Z2857,Z2857⟩⟩,⟨⟨Z715,Z4761,Z715,Z715⟩,⟨(R u93 Z1492 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),Z5752,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3029 124),Z6620,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3302 124),Z7338,(R u65 Z126 65)⟩,⟨Z1122,Z4872,Z1122,Z1122⟩,⟨Z1755,(R (R Z5411 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6114,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3533,Z7692,Z331⟩,⟨Z1229,Z5127,Z1229,Z1229⟩,⟨Z1937,Z5531,Z1937,Z1937⟩,⟨Z2774,Z6356,Z2774,Z2774⟩⟩,⟨⟨Z504,Z3799,Z504,Z504⟩,⟨Z1382,Z5231,Z1382,Z1382⟩,⟨Z2180,Z5674,Z2180,Z2180⟩,⟨Z2875,Z6500,Z2875,Z2875⟩⟩,⟨⟨(R Z774 u80 80),Z4782,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5333 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z5796,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3089 124),Z6674,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3325,Z7531,(R u65 Z221 65)⟩,⟨Z1145,(R (R Z5057 u20 20) u84 84),Z1145,Z1145⟩,⟨(R (R Z1812 u97 97) u103 103),Z5441,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z6154,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 (R u4 Z358 4) 16),Z3589,Z7747,(R u16 (R u4 Z358 4) 16)⟩,⟨Z1254,Z5148,Z1254,Z1254⟩,⟨Z1969,(R (R Z5561 u39 39) u103 103),Z1969,Z1969⟩,⟨(R Z2810 u39 39),Z6396,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u76 Z543 76),Z3850,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1409,Z5261,Z1409,Z1409⟩,⟨Z2235,Z5704,Z2235,Z2235⟩,⟨(R u113 Z2927 113),Z6546,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,Z4800,Z883,Z883⟩,⟨(R u29 Z1555 29),(R (R Z5353 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3158,Z6702,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3246,Z6981,Z35⟩,⟨Z980,Z4826,Z980,Z980⟩,⟨Z1606,(R (R Z5377 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6038,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3427,Z7635,Z281⟩,⟨Z1184,(R (R Z5081 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u4 Z1834 4),(R (R Z5473 u39 39) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6210,Z2660,Z2660⟩⟩,⟨⟨Z406,Z3645,Z7792,Z406⟩,⟨Z1332,Z5182,Z1332,Z1332⟩,⟨Z2069,Z5610,Z2069,Z2069⟩,⟨Z2844,Z6440,Z2844,Z2844⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3884,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5733,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2985 124),Z6590,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3284,Z7113,(R Z87 u68 68)⟩,⟨Z1101,(R (R Z4851 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1712,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6078,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z297,Z3495,Z7663,Z297⟩,⟨Z1205,Z5105,Z1205,Z1205⟩,⟨(R u109 Z1905 109),Z5498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z6256,Z2748,Z2748⟩⟩,⟨⟨(R Z482 u12 12),Z3735,Z7847,(R Z482 u12 12)⟩,⟨Z1355,(R (R Z5207 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z5649,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2862,Z6476,Z2862,Z2862⟩⟩,⟨⟨(R Z721 u80 80),Z4767,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2330 45),Z5760,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3033 124),Z6626,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3306,Z7376,(R u65 Z130 65)⟩,⟨Z1131,(R (R Z4877 u39 39) u103 103),Z1131,Z1131⟩,⟨(R Z1760 u97 97),Z5419,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2557 113),Z6124,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z343,Z3546,Z7725,Z343⟩,⟨Z1236,Z5132,Z1236,Z1236⟩,⟨Z1947,Z5536,Z1947,Z1947⟩,⟨Z2778,Z6366,Z2778,Z2778⟩⟩,⟨⟨Z525,Z3813,Z525,Z525⟩,⟨Z1386,Z5238,Z1386,Z1386⟩,⟨(R Z2185 u108 108),(R (R Z5681 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2879,Z6512,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4786 u20 20) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z5803,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6681,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3337,Z7542,(R u65 Z233 65)⟩,⟨Z1154,Z5064,Z1154,Z1154⟩,⟨(R (R Z1817 u97 97) u103 103),Z5450,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),Z6164,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3595,Z7759,(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),(R (R Z5157 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5566,Z1974,Z1974⟩,⟨Z2817,Z6404,Z2817,Z2817⟩⟩,⟨⟨(R u76 Z547 76),Z3856,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1413,Z5267,Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z5711,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2939 113),Z6554,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z926,Z4804,Z926,Z926⟩,⟨(R u29 Z1565 29),(R (R Z5359 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R Z5834 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3182,Z6712,Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3206,Z6911,(R u1 Z8 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z4812,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z5849,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z261,Z3355,Z7559,Z261⟩,⟨Z1165,Z5069,Z1165,Z1165⟩,⟨(R u44 Z1823 44),(R (R Z5456 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z6184,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u4 Z371 4) 16),Z3617,Z7765,(R u16 (R u4 Z371 4) 16)⟩,⟨(R u93 Z1299 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,Z5576,Z2043,Z2043⟩,⟨Z2831,Z6416,Z2831,Z2831⟩⟩,⟨⟨Z557,Z3873,Z557,Z557⟩,⟨(R u76 Z1442 76),(R (R Z5277 u39 39) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 Z2253 44),Z5720,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2964,Z6564,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,Z7007,(R u1 Z41 1)⟩,⟨(R Z988 u81 81),Z4834,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u16 Z1626 16),(R (R Z5383 u20 20) u84 84),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6052,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z286,Z3458,Z7646,Z286⟩,⟨Z1193,Z5088,Z1193,Z1193⟩,⟨Z1845,Z5479,Z1845,Z1845⟩,⟨(R Z2677 u84 84),Z6220,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,Z7808,(R u65 Z434 65)⟩,⟨Z1342,(R (R Z5193 u20 20) u84 84),Z1342,Z1342⟩,⟨Z2074,Z5624,Z2074,Z2074⟩,⟨Z2849,Z6450,Z2849,Z2849⟩⟩,⟨⟨Z671,(R (R Z4752 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1485 93),Z5301,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z5741,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2997,Z6606,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u124 Z3295 124),Z7169,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z4858,Z1114,Z1114⟩,⟨(R Z1734 u33 33),(R (R Z5402 u20 20) u84 84),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2530 49),Z6088,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z314,Z3503,Z7676,Z314⟩,⟨Z1216,Z5111,Z1216,Z1216⟩,⟨Z1925,(R (R Z5513 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2757,Z6272,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z489 76),Z3765,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1360,Z5220,Z1360,Z1360⟩,⟨Z2145,Z5657,Z2145,Z2145⟩,⟨Z2867,Z6486,Z2867,Z2867⟩⟩,⟨⟨Z741,Z4772,Z741,Z741⟩,⟨(R u29 Z1501 29),(R (R Z5325 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z5770,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,Z6660,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u20 20),Z3314,Z7511,(R (R (R u4 Z165 4) u12 12) u20 20)⟩,⟨Z1137,Z4885,Z1137,Z1137⟩,⟨(R (R Z1786 u33 33) u39 39),Z5427,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2578 49),Z6136,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3568,Z7736,(R Z351 u103 103)⟩,⟨Z1247,(R (R Z5140 u39 39) u103 103),Z1247,Z1247⟩,⟨Z1956,(R (R Z5543 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2784,Z6380,Z2784,Z2784⟩⟩,⟨⟨(R Z534 u12 12),Z3827,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1396,Z5249,Z1396,Z1396⟩,⟨(R u44 Z2198 44),Z5687,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2884,Z6524,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z792 16),(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1533 93),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z5813,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6690,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,Z6954,(R u65 Z19 65)⟩,⟨Z954,Z4817,Z954,Z954⟩,⟨(R u93 Z1590 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,Z5871,Z2475,Z2475⟩⟩,⟨⟨Z268,Z3375,Z7596,Z268⟩,⟨Z1175,(R (R Z5074 u20 20) u84 84),Z1175,Z1175⟩,⟨(R u44 (R u4 Z1827 4) 44),Z5460,(R u44 (R u4 Z1827 4) 44),(R u44 (R u4 Z1827 4) 44)⟩,⟨(R Z2649 u60 60),Z6192,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z389,Z3633,Z7774,Z389⟩,⟨Z1311,(R (R Z5170 u39 39) u103 103),Z1311,Z1311⟩,⟨Z2049,Z5594,Z2049,Z2049⟩,⟨(R Z2837 u103 103),Z6428,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),Z3877,(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨(R u76 Z1451 76),Z5283,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R Z5725 u39 39) u103 103),(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R Z2970 u60 60),Z6572,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3268,Z7027,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R Z4841 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1650,(R (R Z5388 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u113 Z2511 113),Z6060,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3464,Z7654,Z290⟩,⟨Z1197,Z5093,Z1197,Z1197⟩,⟨(R Z1865 u108 108),(R (R Z5484 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6232,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,Z7835,(R u65 Z447 65)⟩,⟨Z1348,(R (R Z5199 u20 20) u84 84),Z1348,Z1348⟩,⟨(R Z2080 u103 103),(R (R Z5630 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2853,Z6458,Z2853,Z2853⟩⟩,⟨⟨Z688,Z4758,Z688,Z688⟩,⟨(R u93 Z1489 93),Z5309,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z5746,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),Z6614,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3299,Z7312,(R u1 Z103 1)⟩,⟨Z1119,Z4867,Z1119,Z1119⟩,⟨Z1751,(R (R Z5407 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6096,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3528,Z7681,(R Z325 u39 39)⟩,⟨(R Z1224 u20 20),Z5118,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1934,Z5525,Z1934,Z1934⟩,⟨Z2769,Z6292,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z499 76),Z3794,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1369,(R (R Z5227 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2156,(R (R Z5664 u39 39) u103 103),Z2156,Z2156⟩,⟨Z2872,Z6494,Z2872,Z2872⟩⟩,⟨⟨(R Z771 u80 80),Z4777,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R (R Z5792 u39 39) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3083 124),Z6668,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3320,Z7526,(R u1 Z195 1)⟩,⟨Z1142,Z4899,Z1142,Z1142⟩,⟨Z1799,(R (R Z5435 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3582,Z7740,(R u16 Z355 16)⟩,⟨Z1251,Z5144,Z1251,Z1251⟩,⟨Z1965,Z5557,Z1965,Z1965⟩,⟨Z2792,Z6388,Z2792,Z2792⟩⟩,⟨⟨(R u76 Z539 76),Z3843,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1406,Z5257,Z1406,Z1406⟩,⟨Z2230,Z5697,Z2230,Z2230⟩,⟨Z2893,Z6536,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R (R Z4797 u20 20) u84 84),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨Z1552,(R (R Z5348 u20 20) u84 84),Z1552,Z1552⟩,⟨(R u45 Z2395 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6697,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3235,Z6974,(R u65 Z25 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z4822,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u93 Z1594 93),(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),Z6030,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z275,Z3413,Z7611,Z275⟩,⟨Z1181,(R (R Z5078 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u4 Z1831 4),(R (R Z5465 u39 39) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6200,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z402 u68 68),Z3641,Z7786,(R Z402 u68 68)⟩,⟨Z1323,Z5177,Z1323,Z1323⟩,⟨Z2056,Z5606,Z2056,Z2056⟩,⟨Z2841,Z6434,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),Z3881,(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u68 68) 76) u80 80) u108 108)⟩,⟨(R u29 Z1468 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2309 45),(R (R Z5730 u39 39) u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2979,Z6584,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3278,Z7067,(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z4848,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1656 u80 80),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2522,Z6068,Z2522,Z2522⟩⟩,⟨⟨Z294,Z3489,Z7659,Z294⟩,⟨Z1201,Z5100,Z1201,Z1201⟩,⟨(R (R Z1869 u68 68) u108 108),Z5490,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2731,Z6248,Z2731,Z2731⟩⟩,⟨⟨Z469,Z3729,Z7844,Z469⟩,⟨Z1352,(R (R Z5203 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u109 Z2110 109),Z5641,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2858,Z6470,Z2858,Z2858⟩⟩,⟨⟨(R Z718 u80 80),Z4763,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3030 124),Z6622,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3303 124),Z7341,(R u65 Z127 65)⟩,⟨Z1124,Z4874,Z1124,Z1124⟩,⟨Z1756,(R (R Z5413 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6118,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z332,Z3536,Z7693,Z332⟩,⟨Z1230,Z5129,Z1230,Z1230⟩,⟨Z1939,Z5533,Z1939,Z1939⟩,⟨Z2775,Z6358,Z2775,Z2775⟩⟩,⟨⟨Z510,Z3800,Z510,Z510⟩,⟨Z1383,Z5233,Z1383,Z1383⟩,⟨Z2182,Z5678,Z2182,Z2182⟩,⟨Z2876,Z6502,Z2876,Z2876⟩⟩,⟨⟨Z776,Z4783,Z776,Z776⟩,⟨(R u29 Z1509 29),(R (R Z5334 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z5798,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3091 124),Z6676,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3326,Z7537,(R u65 Z226 65)⟩,⟨Z1146,Z5058,Z1146,Z1146⟩,⟨(R (R Z1813 u97 97) u103 103),Z5443,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2602 113),Z6156,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3591,Z7754,(R u4 Z359 4)⟩,⟨(R u29 Z1255 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R (R Z5562 u39 39) u103 103),Z1971,Z1971⟩,⟨(R Z2811 u39 39),Z6398,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u76 Z544 76),Z3852,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z5707,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2928 113),Z6548,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z4801,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z5354 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3169,Z6706,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3258,Z6987,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z983 u81 81) u84 84),Z4827,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u16 Z1618 16),(R (R Z5378 u20 20) u84 84),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2491 49),Z6040,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z282,Z3430,Z7638,Z282⟩,⟨Z1186,(R (R Z5082 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u44 Z1835 44),Z5474,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 Z2662 124),Z6212,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,Z7793,(R u1 Z408 1)⟩,⟨Z1333,Z5183,Z1333,Z1333⟩,⟨Z2070,(R (R Z5617 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2845,Z6442,Z2845,Z2845⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3885,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z5294,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5734,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2986 124),Z6592,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z88,(R Z3287 u60 60),Z7114,Z88⟩,⟨Z1107,Z4852,Z1107,Z1107⟩,⟨Z1723,(R (R Z5397 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z298,Z3496,Z7664,Z298⟩,⟨Z1209,Z5106,Z1209,Z1209⟩,⟨(R u109 Z1906 109),Z5501,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,Z6258,Z2749,Z2749⟩⟩,⟨⟨(R Z483 u12 12),Z3739,Z7848,(R Z483 u12 12)⟩,⟨Z1356,Z5213,Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5652,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2863,Z6478,Z2863,Z2863⟩⟩,⟨⟨Z722,(R (R Z4768 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1497 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2331 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3034 124),Z6628,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R u124 Z3307 124),Z7383,(R Z139 u68 68)⟩,⟨Z1132,(R (R Z4878 u39 39) u103 103),Z1132,Z1132⟩,⟨(R Z1761 u97 97),Z5421,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2558 113),Z6128,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,Z3547,Z7726,Z347⟩,⟨Z1237,Z5136,Z1237,Z1237⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨Z2780,Z6368,Z2780,Z2780⟩⟩,⟨⟨Z528,Z3818,Z528,Z528⟩,⟨Z1388,(R (R Z5239 u39 39) u103 103),Z1388,Z1388⟩,⟨(R Z2186 u108 108),(R (R Z5682 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2880,Z6514,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4787 u20 20) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1529 93),(R (R Z5339 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z5805,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3100 124),Z6682,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z244,Z3339,Z7543,Z244⟩,⟨Z1155,(R (R Z5065 u39 39) u103 103),Z1155,Z1155⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6172,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u4 Z364 4) 16),Z3596,Z7760,(R u16 (R u4 Z364 4) 16)⟩,⟨(R u93 Z1286 93),Z5158,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5570,Z1975,Z1975⟩,⟨Z2818,Z6408,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z548 76),Z3857,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1414,Z5268,Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z5715,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2942,Z6556,Z2942,Z2942⟩⟩,⟨⟨Z927,(R (R Z4805 u39 39) u103 103),Z927,Z927⟩,⟨(R u29 Z1566 29),(R (R Z5361 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z5837 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3183,Z6892,Z3183,Z3183⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40514 ok40514)
