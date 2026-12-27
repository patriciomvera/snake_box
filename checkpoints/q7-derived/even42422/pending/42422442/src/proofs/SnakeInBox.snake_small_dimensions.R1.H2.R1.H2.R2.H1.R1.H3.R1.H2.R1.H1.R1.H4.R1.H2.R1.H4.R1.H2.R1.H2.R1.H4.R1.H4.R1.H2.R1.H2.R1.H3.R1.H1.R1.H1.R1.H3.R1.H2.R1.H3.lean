import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 10671595665) (lf 100066161770526) (lf 10671595665) (lf 10671595665)) (node (lf 581699) (lf 954868679756595264) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1062930883168108564) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 112163071557696) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 891797947766325260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1067481769849749676) (lf 1071971067906097208) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7527046286980775231620) (lf 918826693899681832) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 6641584558137745408030) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579145) (lf 91269867831334) (lf 132505178579145) (lf 132505178579145)) (lf 1711431637323710524)) (node (node (lf 29139004465157) (lf 702640711941718032) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 6715425585324827770924) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 16845275240) (lf 1827019) (lf 1827019)) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 112161460944936) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1080973869248675912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 108862657576996) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812293645844612) (lf 1080971122617221136) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 90068884478223274941366282) (lf 13690994764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1130533258372415502) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735727)) (node (node (lf 81605370651179753903570950) (lf 918841538044854318) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64325255864357) (lf 900806793335734302) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 1269864) (lf 14295916691) (lf 14295916691)) (lf 17047617728)) (node (node (lf 1237015) (lf 7379481334988652527632) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 9371900847131911159852) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 107761266884616) (lf 761933) (lf 761933)) (lf 3522863))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 131952938975276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 139646433230926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 13282160193960348811304) (lf 15838576696) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 15944059559947) (lf 13087801408) (lf 15944059559947) (lf 15944059559947)) (node (lf 11068532865973856059404) (lf 139654083887216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806735) (lf 747682760361295894) (lf 61028331806735) (lf 61028331806735)) (lf 16175194349)) (node (node (lf 9346855575561) (lf 954875284275494988) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 774711501327269928) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 138004682096696) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 963857191810515078) (lf 900799096754339856) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 918829987938271278) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 78074720927756) (lf 6375989279) (lf 6375989279)) (lf 3440961))) (node (node (node (lf 4764917767) (lf 3277175) (lf 4764917767) (lf 4764917767)) (node (lf 127005875314855) (lf 112162266251316) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101424440460528091144) (lf 1130517864806744072) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129722466349) (lf 13959594064) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479093899) (lf 17046683715) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142328850567594852390) (lf 9371765730346996776988) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843434569) (lf 137998776582166) (lf 62127843434569) (lf 62127843434569)) (lf 69826975260759)) (node (node (lf 936828446616682632) (lf 86871082516496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 104465886920854) (lf 900812289685913640) (lf 104465886920854) (lf 104465886920854)) (node (lf 1761493) (lf 108862053875782) (lf 1761493) (lf 1761493)) (lf 3277079)) (node (node (lf 10537312397) (lf 95667980976156) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 8855337974269622157364) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 129751902421006) (lf 1876163) (lf 1876163)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10604478608) (lf 10603839518) (lf 10604478608) (lf 10604478608)) (node (lf 1630403) (lf 954868680561950784) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 90170020102166) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083120300038) (lf 116561319460899) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727112224777) (lf 12885688384) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 137998105378828) (lf 1679437) (lf 1679437)) (node (lf 62129856897071) (lf 936856482552086596) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 43431850270727) (lf 1080971124227833896) (lf 43431850270727) (lf 43431850270727)) (node (lf 16308936883) (lf 774706003769131038) (lf 16308936883) (lf 16308936883)) (node (lf 131955422757064) (lf 137999850307622) (lf 131955422757064) (lf 131955422757064)) (lf 1720444884563640414)) (node (node (lf 99516339626131) (lf 6641539514444890226704) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 810742497369554988) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 138004547928172) (lf 1728667) (lf 1728667)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172895966150788) (lf 963882476215320652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 130852890460196) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 11745452171) (lf 14362001486) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 1130493676355878932) (lf 114912724033677) (lf 114912724033677)) (lf 1080995317913796782)) (node (node (lf 87420906365063) (lf 878307492533633076) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 963857187447881758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 15973179502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3219847)) (node (node (lf 47830836371463) (lf 8855247882485865283600) (lf 47830836371463) (lf 47830836371463)) (node (lf 532541) (lf 7084360467899201519662) (lf 532541) (lf 532541)) (node (lf 14832803997) (lf 129751499767816) (lf 14832803997) (lf 14832803997)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 25841275035655) (lf 105564793733166) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575395639430) (lf 1144046255204073568) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726091) (lf 108864805060676) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 639011) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 6346436651858344083484) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 137998776074262) (lf 61028197523471) (lf 61028197523471)) (lf 132507124990160)) (node (node (lf 1225023080250851340) (lf 116561319460942) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633258023) (lf 6715425583125804515368) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907527) (lf 1130512371275055172) (lf 65427317907527) (lf 65427317907527)) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 7822338300747308433424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592287) (lf 1080959575597367342) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 9395699724) (lf 17114587295) (lf 17114587295)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 127005338427527) (lf 12080382004) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027399367) (lf 137997837041672) (lf 14027399367) (lf 14027399367)) (node (lf 110016382146554406048989228) (lf 950376) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 918841536836894748) (lf 112709673787525) (lf 112709673787525)) (node (lf 96218744414351) (lf 918820092333621276) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 137999715598372) (lf 62127843434513) (lf 62127843434513)) (lf 69826975031351)) (node (node (lf 5570207763) (lf 98965710602256) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 9371846801737359360040) (lf 35737953558569) (lf 35737953558569)) (node (lf 778333) (lf 138001997791302) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 34636696838159) (lf 109961632350236) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 1144013269855109172) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 8781587005880947834894) (lf 1892547) (lf 1892547)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 131951999451166) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 918844280381472840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741613220) (lf 114359276273686) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 110512261111943) (lf 878288798419763216) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342758052) (lf 13422411848) (lf 11342758052) (lf 11342758052)) (node (lf 59928820162629) (lf 738675560569667598) (lf 59928820162629) (lf 59928820162629)) (lf 69826438324303)) (node (node (lf 25840603750411) (lf 918841537910636588) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 7896017198347805163550) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1080978823225868432) (lf 1269816) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 14093884494345342271550)) (node (node (lf 117108525670533) (lf 7822131135164449013776) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 7822284272944942678060) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 76974940848136) (lf 1810525) (lf 1810525)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 125906229469349) (lf 100067101294636) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 954875277631717452) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 114360350015526) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9597722763) (lf 11677319203) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 14227865684) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1130512368053829652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974385)) (node (node (lf 96217938911367) (lf 954870335600754742) (lf 96217938911367) (lf 96217938911367)) (node (lf 103366241173668) (lf 954849988864278558) (lf 103366241173668) (lf 103366241173668)) (node (lf 64327135043605) (lf 1269878) (lf 64327135043605) (lf 64327135043605)) (lf 3318163)) (node (node (lf 100615985488019) (lf 819734303461523472) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 9371765740242601426990) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 936823494652919816) (lf 6510338135) (lf 6510338135)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 56628003266567) (lf 116559910174766) (lf 56628003266567) (lf 56628003266567)) (node (lf 40136939708425) (lf 1130481580922486792) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 114362497499206) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143932933) (lf 14362894422) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 7895981168451274506268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 936833944711200790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986896979)) (node (node (lf 114908697059469) (lf 139651063988302) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104730989123407855654) (lf 810740298346299432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134471) (lf 138001863475268) (lf 14430134471) (lf 14430134471)) (lf 3244303)) (node (node (lf 1286299) (lf 1080943082922950672) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 1144009971320225838) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 666610813934665742) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 8486285992611741450374) (lf 112162400469046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455598217) (lf 698140415009931276) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823949) (lf 15838658668) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95118293049477) (lf 900827138461597726) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 954848889352650780) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 137999716089892) (lf 53331750395921) (lf 53331750395921)) (lf 2089211)) (node (node (lf 14161191059) (lf 112159850332176) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271937314856) (lf 963862685006020648) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 778267) (lf 114359612014672) (lf 778267) (lf 778267)) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 117658213859356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 7896107283534492270646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 9932570644) (lf 1925283) (lf 1925283)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 98967321215016) (lf 1351843) (lf 1351843)) (node (lf 125908377247941) (lf 1144024264971239496) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 10067296278) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261177481) (lf 918841536031588368) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 1130511268139532302) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110621361578709332567834670)) (node (node (lf 43432789794823) (lf 94568939520044) (lf 43432789794823) (lf 43432789794823)) (node (lf 29140480991253) (lf 864777995108745246) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151123) (lf 13288824902) (lf 5839151123) (lf 5839151123)) (lf 2089201)) (node (node (lf 954848892909928580) (lf 756683908678221840) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1400987) (lf 963864884029276204) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 666607515399782408) (lf 6510321693) (lf 6510321693)) (lf 3506477))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 11543363628) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 117654187327566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 13153894456) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624270987) (lf 12214255651) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 131955757547606) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 1130534358286712852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722695761)) (node (node (lf 783713206245908618) (lf 107215269396544) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103366241058964) (lf 1080950779504492574) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832804037) (lf 138002668585016) (lf 14832804037) (lf 14832804037)) (lf 3482023)) (node (node (lf 118208171532423) (lf 7822284257551779889168) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559213) (lf 864786792409727022) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 882780300735184904) (lf 6376054863) (lf 6376054863)) (lf 3522875))) (node (node (node (lf 1543626759) (lf 3342709) (lf 1543626759) (lf 1543626759)) (node (lf 100617059377319) (lf 139649654702126) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 16845438984) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742765) (lf 13288521798) (lf 7315742765) (lf 7315742765))) (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433647) (lf 810733701276532764) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1130533258909286422) (lf 53331750412365) (lf 53331750412365)) (lf 7852679221)) (node (node (lf 9731940489) (lf 1080981571400237142) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7822239234749645635624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14430036119) (lf 107762542362692) (lf 14430036119) (lf 14430036119)) (lf 3490065)) (node (node (lf 1286173) (lf 1143993478645809168) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 864790089736650804) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 9529917454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227975))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 12214599734) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 16845471756) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 936857579513495608) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6346382602072256233604) (lf 878296496611885096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260750) (lf 1080949679992864796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843385361) (lf 1130511269750145062) (lf 62127843385361) (lf 62127843385361)) (lf 7852630077)) (node (node (lf 1220629) (lf 9664462864) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 1144006672785342504) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 114359612129360) (lf 1810635) (lf 1810635)) (lf 3178789)) (node (node (lf 14966579351) (lf 92369580261406) (lf 14966579351) (lf 14966579351)) (node (lf 1581247) (lf 1080963973644025910) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 882786895388934164) (lf 7852597349) (lf 7852597349)) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 12953313437) (lf 105563719991326) (lf 12953313437) (lf 12953313437)) (node (lf 614467) (lf 105559559356480) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 936830093333495828) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727112241161) (lf 12885540928) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 936833944040112140) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 7674737355146901635140) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7527046286980976582788) (lf 918841537642201128) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 92487031301390908245950482) (lf 7379454321087469649950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724066449) (lf 137999850209318) (lf 114912724066449) (lf 114912724066449)) (lf 2089087)) (node (node (lf 46731190509573) (lf 702640713149677584) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548467) (lf 7379508371979579588652) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 10402840680) (lf 2056415) (lf 2056415)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 11274928168) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 1144024264971386952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 114360215797796) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812294115631238) (lf 10469531676) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11745468587) (lf 131955086458956) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1130534357884059662) (lf 112713566560397) (lf 112713566560397)) (lf 140203773485231)) (node (node (lf 81605370723237347941498886) (lf 107214061289518) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 918821190637289502) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 2056296) (lf 16309215443) (lf 16309215443)) (lf 3162371)) (node (node (lf 30238650327059) (lf 6715425569931664982032) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 8855401020266358947884) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 108860778528776) (lf 6241755165) (lf 6241755165)) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 139649520484396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1080980466318442580) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13282160193960214593576) (lf 15972810808) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 24740957888523) (lf 13423370312) (lf 24740957888523) (lf 24740957888523)) (node (lf 11068532865973856010252) (lf 6715326497336932417564) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 43435743043599) (lf 1130494776001740822) (lf 43435743043599) (lf 43435743043599)) (lf 132507192107217)) (node (node (lf 44531361898509) (lf 963882483530252364) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 6641611585233067819048) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 16845275192) (lf 65426781003847) (lf 65426781003847)) (lf 3211529)) (node (node (lf 963870386419851410) (lf 8855337954478412857360) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 864795044384964764) (lf 9371864819434403758126) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8523603999) (lf 639588116658765836) (lf 8523603999) (lf 8523603999)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3342711) (lf 4765048839) (lf 4765048839)) (node (lf 127004935774343) (lf 12080234548) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614661) (lf 137997836943368) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 13959610448) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552835723) (lf 17047249022) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328842320922066958) (lf 864776896805077020) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523123217) (lf 747687708499165220) (lf 44535523123217) (lf 44535523123217)) (lf 65428660084791)) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 7896107275837910876200) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761481) (lf 138001997692998) (lf 1761481) (lf 1761481)) (lf 3326231)) (node (node (lf 14832345237) (lf 98966515908636) (lf 14832345237) (lf 14832345237)) (node (lf 17114325175) (lf 918833286473154612) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 9530425358) (lf 1876131) (lf 1876131)) (lf 3244363)))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 12886196380) (lf 116558836432926) (lf 12886196380) (lf 12886196380)) (node (lf 1663171) (lf 8855392024062220468288) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 91269531746326) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152083120300036) (lf 9664225296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 57728185999369) (lf 131954281152576) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388921925) (lf 1130534357749841932) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574799) (lf 936857581124190278) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603766799) (lf 1144021519011135528) (lf 25840603766799) (lf 25840603766799)) (node (lf 12282388627) (lf 7379481342685233922078) (lf 12282388627) (lf 12282388627)) (node (lf 114912656949392) (lf 91269867946022) (lf 114912656949392) (lf 114912656949392)) (lf 1720444884563640382)) (node (node (lf 117108525670547) (lf 7379409277394614468624) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 9371756731943835041836) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 138004682145902) (lf 2056395) (lf 2056395)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 139649252048936) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 112156629123148) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 11140530214) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885787659) (lf 11275624488) (lf 2885787659) (lf 2885787659)) (node (lf 15772016811) (lf 786510) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1130494775867523092) (lf 130306155323533) (lf 130306155323533)) (lf 1144046262788374702)) (node (node (lf 96216999387271) (lf 954870335466537012) (lf 96216999387271) (lf 96216999387271)) (node (lf 99517816152213) (lf 86867861684254) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 16846274670) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 47832447049751) (lf 7527091316375616405520) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 9127755784) (lf 14832738461) (lf 14832738461)) (lf 3178809))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 109962840309806) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 16844783643) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 114362363281476) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 639043) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 756690504540028956) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1130511268676403222) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986913395)) (node (node (lf 1225023080250851336) (lf 117660831105102) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633258007) (lf 7084360464600666636328) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 936856485035114564) (lf 65426780905495) (lf 65426780905495)) (lf 3195149)) (node (node (lf 1269787) (lf 8855355968876922372112) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 1144009971320078382) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 114358605185036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 127005875298439) (lf 131953475846196) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 137997837058056) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 966760) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293082253) (lf 89620667432988) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 963856087936253980) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 882795697320525860) (lf 53331750395977) (lf 53331750395977)) (lf 13798732086116386390102)) (node (node (lf 5570224147) (lf 100065222246416) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 7822338313941447966760) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 108862053990470) (lf 761931) (lf 761931)) (lf 3490077)) (node (node (lf 52228882882575) (lf 112160655638556) (lf 52228882882575) (lf 52228882882575)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 90169885884436) (lf 1892515) (lf 1892515)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 139648580960286) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8855355999663247949896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 10067181590) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 756694357259911184) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919873962120) (lf 116561655005256) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535388872717) (lf 747682759824424974) (lf 44535388872717) (lf 44535388872717)) (lf 69826438291535)) (node (node (lf 43432789794827) (lf 94568939372588) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 810734800788160542) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 2056248) (lf 1728595) (lf 1728595)) (lf 17114718431)) (node (node (lf 117110136348821) (lf 9371657637358869921808) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 864785692898099244) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 630578718380752904) (lf 6510321749) (lf 6510321749)) (lf 3375405))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 105564659515436) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 963882476886474828) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454243881) (lf 11140923430) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 13087653934) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964965) (lf 131955623329876) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 1130517865612050452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856946281)) (node (node (lf 6420178585566483398790) (lf 107214598307894) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103366241173652) (lf 963857188119035934) (lf 103366241173652) (lf 103366241173652)) (node (lf 12544308438262509879316) (lf 2056310) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3326211)) (node (node (lf 118208171532435) (lf 7379562399781945344016) (lf 118208171532435) (lf 118208171532435)) (node (lf 499757) (lf 7379562416274619760686) (lf 499757) (lf 499757)) (node (lf 6510338127) (lf 74773770469384) (lf 6510338127) (lf 6510338127)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 117659421818926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 1130485978969063432) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 13288407110) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 786467) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 783712103512260636) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 1130517865746268182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16309182643)) (node (node (lf 9731956873) (lf 116561319559252) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730988573316399126) (lf 8855247895680004816936) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 1130533261996294212) (lf 14430134423) (lf 14430134423)) (lf 3293455)) (node (node (lf 1302683) (lf 1143993478645661712) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 7896026217641687826484) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 82472901722126) (lf 193520556818512) (lf 193520556818512)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 12214452278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490495625) (lf 738675560435449868) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823917) (lf 891820483057057848) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112710479093893) (lf 107212987547678) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780147877691534) (lf 9371900838335818137628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418129) (lf 11141341222) (lf 62127843418129) (lf 62127843418129)) (lf 2056435)) (node (node (lf 12013723795) (lf 9664315408) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 92365419823144) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 138002668781648) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3473695)) (node (node (lf 10551960982613777399822) (lf 10469769244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 175926223028284) (lf 918834385984782390) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 108861583835156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 100066832859176) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 954873078608461896) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 91270471270436) (lf 7047274535) (lf 7047274535))) (node (node (lf 756683911430455428) (lf 107212048023568) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154485291) (lf 13690847308) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 1130512367651176462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110620845065368920025317422)) (node (node (lf 43433863536647) (lf 1080971124496269356) (lf 43433863536647) (lf 43433863536647)) (node (lf 64324987412517) (lf 7896071241543333707806) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438002440724053245970) (lf 16845946950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2089153)) (node (node (lf 954862087519248530) (lf 9371702673355143708688) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056363) (lf 94564443078700) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 90169080578056) (lf 6241820749) (lf 6241820749)) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 116559775957036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 1080981565829988430) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040680) (lf 13288128568) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 11068316684945203691532) (lf 139652339056726) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898083468) (lf 137998642348052) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792662171752)) (node (node (lf 783713206245908614) (lf 918844288233209928) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1499191) (lf 1144001175227203614) (lf 1499191) (lf 1499191)) (node (lf 14295802005) (lf 16845176888) (lf 14295802005) (lf 14295802005)) (lf 3514795)) (node (node (lf 118209782210711) (lf 8855301925681393827856) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559197) (lf 9371810776238875213870) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 7674737322161552801800) (lf 8523604055) (lf 8523604055)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3162487) (lf 2617368583) (lf 2617368583)) (node (lf 96218610196615) (lf 100067638165556) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 137997836550152) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194661) (lf 13959495760) (lf 7584194661) (lf 7584194661))) (node (node (lf 95117487743115) (lf 16107044931) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810447) (lf 8855247889082935050268) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843434573) (lf 1071941933532561430) (lf 62127843434573) (lf 62127843434573)) (lf 7852564533)) (node (node (lf 114908697043081) (lf 131948912312355) (lf 114908697043081) (lf 114908697043081)) (node (lf 104465887019174) (lf 819747497601056808) (lf 104465887019174) (lf 104465887019174)) (node (lf 122609976533143) (lf 138001863589956) (lf 122609976533143) (lf 122609976533143)) (lf 3522833)) (node (node (lf 10478164998020038606868) (lf 86871887822876) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 864790090944610356) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 108861181181966) (lf 1892581) (lf 1892581)) (lf 3260743))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 85221546852364) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 108858631045176) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7526974222789667537028) (lf 819747494782369827) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664227982) (lf 1144000075715575836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192721) (lf 891803996086911014) (lf 62128917192721) (lf 62128917192721)) (lf 208914994790460)) (node (node (lf 29139004465171) (lf 131951059927056) (lf 29139004465171) (lf 29139004465171)) (node (lf 516123) (lf 9372026945722454507560) (lf 516123) (lf 516123)) (node (lf 2056413) (lf 138002668896336) (lf 2056413) (lf 2056413)) (lf 3195173)) (node (node (lf 12819095695) (lf 94568603549726) (lf 12819095695) (lf 12819095695)) (node (lf 1581245) (lf 1144014369366736950) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 891794094777892884) (lf 7047258181) (lf 7047258181)) (lf 3162451))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 12953313425) (lf 109961766567966) (lf 12953313425) (lf 12953313425)) (node (lf 680003) (lf 1080969471202017344) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 8781587009179482718228) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 116561118134336) (lf 31338833158153) (lf 31338833158153)) (node (lf 13758980235) (lf 1130517865075179532) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 891820485338775620) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 954870334661230632) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 756691605259616286) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579089) (lf 1130533259983028262) (lf 132505178579089) (lf 132505178579089)) (lf 69826975227999)) (node (node (lf 46732801187861) (lf 8855139796094808195088) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 810742496161595436) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 16845291624) (lf 1728715) (lf 1728715)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 9372026963314640552008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 11006705700) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294115631236) (lf 13087506460) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11611234443) (lf 139651667968076) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301381) (lf 137998239694862) (lf 121510062301381) (lf 121510062301381)) (lf 140203773452463)) (node (node (lf 87420906365067) (lf 954870335063883822) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538661720085) (lf 7896125284738862252062) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134419) (lf 15838961772) (lf 14430134419) (lf 14430134419)) (lf 3187075)) (node (node (lf 47830836371475) (lf 7084360451406527102992) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 1080958476085887020) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 114358336749576) (lf 761885) (lf 761885)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 98967723868206) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1144030862041153620) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976939) (lf 950328) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143932939) (lf 13690830883) (lf 42333143932939) (lf 42333143932939)) (node (lf 130303739125925) (lf 711654509474201628) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 10403102742) (lf 61028197556239) (lf 61028197556239)) (lf 16175194321)) (node (node (lf 44531361898505) (lf 112163273048140) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 7379481348182792060968) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 16845291576) (lf 47834326425623) (lf 47834326425623)) (lf 3293449)) (node (node (lf 963870385950048390) (lf 9371846788543219826704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 963865983540903982) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 666609714423037964) (lf 17114587351) (lf 17114587351)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 116560312827956) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512069) (lf 1130533257969762312) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 15838576744) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321394720901) (lf 756694358065217564) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 900805693824106524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192783) (lf 11007123492) (lf 62128917192783) (lf 62128917192783)) (lf 69826975162455)) (node (node (lf 1543675923) (lf 94567664025616) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 900812290893873192) (lf 35737953558581) (lf 35737953558581)) (node (lf 1745097) (lf 1130533262130511942) (lf 1745097) (lf 1745097)) (lf 3375389)) (node (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 98962489589812) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 936826793187803150) (lf 1925351) (lf 1925351)) (lf 3293515)))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 1138821) (lf 1138821)) (node (lf 12886196368) (lf 117658348077086) (lf 12886196368) (lf 12886196368)) (node (lf 1728707) (lf 1080969471202164800) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 10066788374) (lf 15906676901) (lf 15906676901))) (node (node (lf 92918464454791) (lf 13087408144) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 139650862661696) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710733) (lf 137998105477132) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 114356994768976) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789811215) (lf 900827139401121836) (lf 43432789811215) (lf 43432789811215)) (node (lf 16308953267) (lf 7895990176750040891422) (lf 16308953267) (lf 16308953267)) (node (lf 131955422757008) (lf 137999850324006) (lf 131955422757008) (lf 131955422757008)) (lf 1720444884563509310)) (node (node (lf 117110136283283) (lf 7526983229984559317008) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 138004682162286) (lf 1663131) (lf 1663131)) (lf 3326247))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 95669054717996) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 1080976068271784012) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 107763280150566) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 13087604776) (lf 2885804043) (lf 2885804043)) (node (lf 8633859947400709554314) (lf 16107044942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 10403086356) (lf 130306960629957) (lf 130306960629957)) (lf 1144046262788341934)) (node (node (lf 96217938927759) (lf 98962489376803) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996881045) (lf 1080950779504345118) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 1269876) (lf 46734814781461) (lf 46734814781461)) (lf 3260675)) (node (node (lf 10256777031044682629126) (lf 819734302253563920) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074909) (lf 7896026214343152943150) (lf 4094074909) (lf 4094074909)) (node (lf 121510263619740) (lf 882780298319167496) (lf 121510263619740) (lf 121510263619740)) (lf 3211577))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 30239724199943) (lf 112161863598126) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 16845176859) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 13154189380) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 1597518) (lf 42334217707533) (lf 42334217707533)) (node (lf 846771849111306380) (lf 756690505747988508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 891797948437413910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679251)) (node (node (lf 79724190736521) (lf 13087014990) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 7379508369780556333096) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 1130517868833275972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3244301)) (node (node (lf 237595) (lf 9371864802941729341456) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 954858784957300782) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 129751768203276) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 6715398561535624495238) (lf 139650057355316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512009) (lf 698136016963354636) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873069) (lf 130857722298476) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479126669) (lf 774708756708950046) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971407) (lf 85768350056476) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 1130533259848810532) (lf 62127843418185) (lf 62127843418185)) (lf 13798732086116386390070)) (node (node (lf 10134659219) (lf 105562780467216) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616424) (lf 918826689403387944) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761883) (lf 138001997807686) (lf 761883) (lf 761883)) (lf 3522845)) (node (node (lf 10551816850382935736334) (lf 10469621788) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 864791190456238134) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 8707601874500905631764) (lf 1990891) (lf 1990891)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 94569274638376) (lf 352291) (lf 352291)) (node (lf 117111747322053) (lf 963880277192065096) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 129752439291926) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 878297594512916496) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342758024) (lf 13422559304) (lf 11342758024) (lf 11342758024)) (node (lf 59928820162573) (lf 10403037198) (lf 59928820162573) (lf 59928820162573)) (lf 61029808201775)) (node (node (lf 43433863536651) (lf 107213927071788) (lf 43433863536651) (lf 43433863536651)) (node (lf 31339638579237) (lf 819742000042917918) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 13154607172) (lf 5839167571) (lf 5839167571)) (lf 17114718399)) (node (node (lf 117110136283269) (lf 6715371526736136437776) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 8855337969871575646252) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 78074452492296) (lf 6510321741) (lf 6510321741)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 109962706092076) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630151012359) (lf 1080976068271931468) (lf 56630151012359) (lf 56630151012359)) (node (lf 62129454227529) (lf 129753513033766) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 12080021539) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 139652204838996) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 137998642249748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946257)) (node (node (lf 711647915559436422) (lf 954870336271843392) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 99517749035156) (lf 8855401012569777553438) (lf 99517749035156) (lf 99517749035156)) (node (lf 14295916741) (lf 138001863180344) (lf 14295916741) (lf 14295916741)) (lf 3350935)) (node (node (lf 118209782145171) (lf 7527136352371890192400) (lf 118209782145171) (lf 118209782145171)) (node (lf 499741) (lf 7527136368864564609070) (lf 499741) (lf 499741)) (node (lf 8523620447) (lf 7305793433487435923464) (lf 8523620447) (lf 8523620447)) (lf 3473723))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 11677728814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 1130494775062216712) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584194667) (lf 129755660517446) (lf 7584194667) (lf 7584194667))) (node (node (lf 80999653353768227677749252) (lf 786499) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 810733700068573212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 85222218334230) (lf 1712209) (lf 1712209)) (lf 137455262646450)) (node (node (lf 114908697059465) (lf 1080980471888609364) (lf 114908697059465) (lf 114908697059465)) (node (lf 100617327796375) (lf 9371756729744811786280) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038151) (lf 1130534361507938372) (lf 14967038151) (lf 14967038151)) (lf 3408145)) (node (node (lf 1269907) (lf 8855391997673941401616) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 9371765743541136310324) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 90169483231246) (lf 193520556802128) (lf 193520556802128)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 116560447045686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399305) (lf 747682759690207244) (lf 14027399305) (lf 14027399305)) (node (lf 132507057627309) (lf 936856480001851448) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 1144021518340046878) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 963856088607408156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 16845684774) (lf 62128917192777) (lf 62128917192777)) (lf 2056427)) (node (node (lf 14161207443) (lf 116557896908816) (lf 14161207443) (lf 14161207443)) (node (lf 499755) (lf 1080956277062484008) (lf 499755) (lf 499755)) (node (lf 1827037) (lf 1130534362313244752) (lf 1827037) (lf 1827037)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 131951865233436) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028280) (lf 9371864823832450269238) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 114359142055956) (lf 1876069) (lf 1876069)) (lf 3178833)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 105564391079976) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 8855392028460266979400) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986864231) (lf 11006312484) (lf 7986864231) (lf 7986864231))) (node (node (lf 900799099506311300) (lf 954870333050617872) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468875) (lf 116561923440716) (lf 3154468875) (lf 3154468875)) (node (lf 114912724082885) (lf 1130517865209397262) (lf 114912724082885) (lf 114912724082885)) (lf 132507192090799)) (node (node (lf 43433863667727) (lf 810743593928343587) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412501) (lf 864777996316704798) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 13959913552) (lf 14430150867) (lf 14430150867)) (lf 17114734785)) (node (node (lf 954862087049461892) (lf 7084324422609508073488) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056347) (lf 1144008871808450604) (lf 2056347) (lf 2056347)) (node (lf 761941) (lf 91268592222216) (lf 761941) (lf 761941)) (lf 3457327))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 117659287601196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 1144031961552699470) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 13959299128) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7453250302387237781643) (lf 12885426211) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059428) (lf 16107044960) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 61028331806791) (lf 137998642364436) (lf 61028331806791) (lf 61028331806791)) (lf 1657386792662171728)) (node (node (lf 783713206178758790) (lf 109964249645128) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 9372026940224896368670) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 138004547862584) (lf 121510330671253) (lf 121510330671253)) (lf 3547567)) (node (node (lf 118209782145159) (lf 7527172381168909221904) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 900815588220796974) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 891787499989942280) (lf 6376054815) (lf 6376054815)) (lf 3375425))) (node (node (node (lf 4764852231) (lf 3211639) (lf 4764852231) (lf 4764852231)) (node (lf 127005338443943) (lf 105565196386356) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194637) (lf 129756331606096) (lf 7584194637) (lf 7584194637))) (node (node (lf 112709673787531) (lf 16107724912) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049777679) (lf 7084369465202851627036) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523155985) (lf 1130534358420930582) (lf 44535523155985) (lf 44535523155985)) (lf 7852433461)) (node (node (lf 14026940557) (lf 131954482479200) (lf 14026940557) (lf 14026940557)) (node (lf 104465887019158) (lf 7379562412976084877352) (lf 104465887019158) (lf 104465887019158)) (node (lf 999917328870719638) (lf 936857584546742342) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178773)) (node (node (lf 10478164998020038606860) (lf 92369446043676) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 9371810779537410097204) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 114358739402766) (lf 1925349) (lf 1925349)) (lf 3293511))) (node (node (node (lf 22541129293831) (lf 3408255) (lf 22541129293831) (lf 22541129293831)) (node (lf 57727112241189) (lf 139650191573046) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 882790748511567884) (lf 7181295691) (lf 7181295691)) (node (lf 8855504637150434525356) (lf 114356189265976) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046280383705464964) (lf 900812289282998307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 9372026939125384740892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461298487368) (lf 1130512369261789222) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 208914994659388)) (node (node (lf 46731190509587) (lf 139647641436176) (lf 46731190509587) (lf 46731190509587)) (node (lf 417835) (lf 6641611587432091074604) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 138004547862632) (lf 1810587) (lf 1810587)) (lf 3227941)) (node (node (lf 14966579343) (lf 95668115193886) (lf 14966579343) (lf 14966579343)) (node (lf 1597507) (lf 900825483825446976) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 936830091722686484) (lf 7047258149) (lf 7047258149)) (lf 3293523))))) (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 12953297041) (lf 112160789856286) (lf 12953297041) (lf 12953297041)) (node (lf 1614019) (lf 1144019866924728384) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1062930883705405460) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 1597475) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57728185999397) (lf 117660629778496) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053954476615417994) (lf 85221547245580) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129856897103) (lf 936856481612562500) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 17043571204107) (lf 92365419511843) (lf 17043571204107) (lf 17043571204107)) (node (lf 12148170899) (lf 6641602572536254922782) (lf 12148170899) (lf 12148170899)) (node (lf 132505178546321) (lf 1130534359494672422) (lf 132505178546321) (lf 132505178546321)) (lf 69826975227967)) (node (node (lf 10182981059645083369476) (lf 9371648630159615164432) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 7822230229749414133804) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1130534364192292972) (lf 2056403) (lf 2056403)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 11275075624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 954875276826361932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 129753378816036) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 10603749406) (lf 1138699) (lf 1138699)) (node (lf 15772000427) (lf 14227767374) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323589) (lf 1130485979774369812) (lf 130306155323589) (lf 130306155323589)) (lf 1144046262788374758)) (node (node (lf 96216999387275) (lf 1144021519413788718) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 8855355976573503766558) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 16846258284) (lf 16309182611) (lf 16309182611)) (lf 3195139)) (node (node (lf 47832446984211) (lf 7822230214356251344912) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575901) (lf 1144008871808598060) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 9127657480) (lf 14832804045) (lf 14832804045)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 100067235512366) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 1080981565830070358) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 966712) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 13691805772) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125901) (lf 9371657643955939688476) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232104501263) (lf 16845553686) (lf 52232104501263) (lf 52232104501263)) (lf 16175177937)) (node (node (lf 44531361882121) (lf 1080976073842098252) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 783718700582027304) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003799) (lf 891820488761327684) (lf 65426781003799) (lf 65426781003799)) (lf 3326217)) (node (node (lf 963870386419851398) (lf 918813494055895056) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592303) (lf 95663954706478) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 15972810856) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743109) (lf 900827138327379996) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 7822338307344378200092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 16845668388) (lf 53331750412305) (lf 53331750412305)) (lf 69826975162423)) (node (node (lf 3422724115) (lf 95667175669776) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 8855337967672552390696) (lf 31339772813353) (lf 31339772813353)) (node (lf 14363033800) (lf 1130534361642156102) (lf 14363033800) (lf 14363033800)) (lf 3391773)) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 882783599270068238) (lf 1990887) (lf 1990887)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (node (lf 12886179984) (lf 10603986974) (lf 12886179984) (lf 12886179984)) (node (lf 1613893) (lf 1144019866924875840) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 108861718052886) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 878287698908119056) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919873962120) (lf 112163608428616) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132727140421) (lf 85221547360268) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129856700463) (lf 114357128986704) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863553039) (lf 918828892922937388) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308920467) (lf 783713203023888414) (lf 16308920467) (lf 16308920467)) (node (lf 131955422724240) (lf 458779) (lf 131955422724240) (lf 131955422724240)) (lf 1720444884026638398)) (node (node (lf 99516339626117) (lf 711647911196475408) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 864785691690139692) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 16845291636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162411))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 98967589650476) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630151028807) (lf 1144026463994495052) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857387475110) (lf 108862791794726) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 5033287691) (lf 13087637548) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 17046683726) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 137998641856532) (lf 130305886822541) (lf 130305886822541)) (lf 1144045712696983726)) (node (node (lf 96217938911371) (lf 107214464090164) (lf 96217938911371) (lf 96217938911371)) (node (lf 846776247694688404) (lf 1144001175227056158) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 64327135158293) (lf 2056308) (lf 64327135158293) (lf 64327135158293)) (lf 3293443)) (node (node (lf 10256777044238822162438) (lf 7822239221555506102288) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499765) (lf 819750796135940142) (lf 499765) (lf 499765)) (node (lf 1826911) (lf 891787497708126216) (lf 1826911) (lf 1826911)) (lf 3277113))) (node (node (node (lf 1105927) (lf 3539313) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 11677581358) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 16845291547) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957888517) (lf 14228676692) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674276) (lf 8855193845887406506012) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364581849158054887438) (lf 1130512368188047382) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7852679219)) (node (node (lf 9731956877) (lf 131954482479182) (lf 9731956877) (lf 9731956877)) (node (lf 93694038668630720082395158) (lf 7822230227550390878248) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 107762542248004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162383)) (node (node (lf 253979) (lf 79171280289808) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 1080959575597514798) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 936825693676175372) (lf 193520556818524) (lf 193520556818524)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707362447522) (lf 105565330604086) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399365) (lf 698139315498287116) (lf 14027399365) (lf 14027399365)) (node (lf 130307900154029) (lf 15838642284) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552868493) (lf 878297595452440606) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105872015) (lf 1144000075715428380) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192781) (lf 1130534359360454692) (lf 62128917192781) (lf 62128917192781)) (lf 13798700558169410289718)) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423445291048) (lf 8855355982071061905448) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 778315) (lf 114356189265947) (lf 778315) (lf 778315)) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 116558702215196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187619047702584) (lf 900819986267308086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 747678905762365460) (lf 1925315) (lf 1925315)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 95668786282536) (lf 417827) (lf 417827)) (node (lf 125907840344261) (lf 1080973869248528456) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 130851950936086) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261111941) (lf 900827137522073616) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342741640) (lf 131954818023496) (lf 11342741640) (lf 11342741640)) (node (lf 59928551661581) (lf 16845488142) (lf 59928551661581) (lf 59928551661581)) (lf 69826438094895)) (node (node (lf 25840603750407) (lf 954870334929666092) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864371) (lf 9371765731446508404766) (lf 64325255864371) (lf 64325255864371)) (node (lf 7718232147) (lf 16845930564) (lf 7718232147) (lf 7718232147)) (lf 1148555359906676926)) (node (node (lf 810733704834072708) (lf 7379454313390888255504) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 918828888426643500) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 639585917635510280) (lf 794717) (lf 794717)) (lf 3457325))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 125905692565637) (lf 112161729380396) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 116554675683406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 11141038118) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 13087703092) (lf 11476787339) (lf 11476787339)) (node (lf 33538124849165) (lf 14362083414) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 1130533258775068692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489)) (node (node (lf 783705509597364358) (lf 105559559241763) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846776247694688404) (lf 9371909846634584522782) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 117112149942421) (lf 138001997414456) (lf 117112149942421) (lf 117112149942421)) (lf 3416479)) (node (node (lf 100615985488007) (lf 864770298527350800) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559221) (lf 7822284274044454305838) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 7674728314962298044424) (lf 6510338079) (lf 6510338079)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3309941) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120685952352403462) (lf 131953073193006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 10402988040) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 13288505414) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017446539126980612) (lf 1597536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 7822230220953321111580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523156041) (lf 137998776467478) (lf 44535523156041) (lf 44535523156041)) (lf 7852679253)) (node (node (lf 14026940559) (lf 117654187327523) (lf 14026940559) (lf 14026940559)) (node (lf 105015642742935) (lf 7379517376979811090472) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038103) (lf 138001863573572) (lf 14967038103) (lf 14967038103)) (lf 3457297)) (node (node (lf 1269899) (lf 1080943082923098128) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 7527136372163099492404) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 91268994875406) (lf 843877) (lf 843877)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (node (lf 936859236700815496) (lf 10403020812) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 107759119401016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552966797) (lf 774711505823563816) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 8855401011470265925660) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 137999849816102) (lf 53331750363153) (lf 53331750363153)) (lf 7852630109)) (node (node (lf 7748434236364146507923) (lf 117657408552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499739) (lf 1080956277062631464) (lf 499739) (lf 499739)) (node (lf 1810643) (lf 138002668879952) (lf 1810643) (lf 1810643)) (lf 3522847)) (node (node (lf 10671546511) (lf 139648446742556) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 100062001217590) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 129752305074196) (lf 7315726437) (lf 7315726437)) (lf 3211601)))) (node (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 8855401035659521736776) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927751) (lf 107763145932836) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454313395251101828) (lf 107212048171024) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7181033515) (lf 117661435084876) (lf 7181033515) (lf 7181033515)) (node (lf 130306155323595) (lf 137998239596558) (lf 130306155323595) (lf 130306155323595)) (lf 132507192058031)) (node (node (lf 81604190059559036492267526) (lf 900827139535339566) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 900806792127774750) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 16846028880) (lf 16309199059) (lf 16309199059)) (lf 1974465)) (node (node (lf 954862087519248516) (lf 7084333429808762830864) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227824150015983770) (lf 954857685445673004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 9127264264) (lf 6241820701) (lf 6241820701)) (lf 3506479))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 11543511084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 131948912312398) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282128667113555558440) (lf 852024) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 11068532857727317475340) (lf 17046683744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 738675561106538518) (lf 44535523106831) (lf 44535523106831)) (lf 1657386792662138960)) (node (node (lf 1187857) (lf 112163272900684) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 6641602578033813061672) (lf 65424767508531) (lf 65424767508531)) (node (lf 990909030104334484) (lf 130852286480440) (lf 990909030104334484) (lf 990909030104334484)) (lf 3383707)) (node (node (lf 819742003734659206) (lf 900799095546380304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058205) (lf 7822338317239982850094) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 936823496263729160) (lf 8523604047) (lf 8523604047)) (lf 3408193))) (node (node (node (lf 2617434119) (lf 3252619) (lf 2617434119) (lf 2617434119)) (node (lf 100616656707719) (lf 109963242962996) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194605) (lf 130855843250256) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049483) (lf 17046683683) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 819740900531290140) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750412361) (lf 137998776565782) (lf 53331750412361) (lf 53331750412361)) (lf 13724904574675183108148)) (node (node (lf 14026940553) (lf 85771570872336) (lf 14026940553) (lf 14026940553)) (node (lf 100617260679318) (lf 864783493874843688) (lf 100617260679318) (lf 100617260679318)) (node (lf 14430150857) (lf 1130517868967493702) (lf 14430150857) (lf 14430150857)) (lf 3277077)) (node (node (lf 85837127663780156267462668) (lf 94568469331996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 900818887963639860) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 9530310670) (lf 1990885) (lf 1990885)) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 109964048269376) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 1130511268005314572) (lf 5302214667) (lf 5302214667)) (node (lf 1080994218401956012) (lf 1062963868517138488) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7527046286980976582794) (lf 900812295390167080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1130517866820010022) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 208914457788476)) (node (node (lf 46732801122323) (lf 6346382602065745772560) (lf 46732801122323) (lf 46732801122323)) (node (lf 11584834534455200006170) (lf 783720899605282860) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 138004682096744) (lf 1827027) (lf 1827027)) (lf 3260709)) (node (node (lf 8191210140077751713934) (lf 98966650126366) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 918839883542921280) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 81370840236052) (lf 7852630117) (lf 7852630117)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p30980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd347d541ad880210e40d687610fb53ed6311854b08713ece7d180571f6320cc043874590261d121b0c06701410d7e1af838b06c13ebe01c814d1f2500ce10880329f57084c7d54fad84260d0c14082551eee19023c3c7870ea3217c3a84fab8c36017c12a44418812110277fc21302ca0d0412a81af0f121d864218760888b01c42224339845e065419ac33907060cd2375c0771dfd071e2ec86eb104621a442e41c3838e00540e14fa98432010c11d4aff879216dc7ab4683821a043c57f419782da065a33fc6830bba19fa7d3c5a1019a3d4433382c11f4b21cc3cbc84b0f2d3e8e30c863e9f43183c12145378a6e163a7cfc0b101f13e761ef83589f3705b40e04de989d2043c3478de8985713a427d84f318553ad675a82e4906b1eec41a4f998c163ba2112c211005e0ae41124f9782da06727cac19306653e4e05880fc9f23397472f86b31cb53e3e1ed8f0a8f730dfc3e487b88f5321943d44f8d816203ea7c5c1d703a203ea7c4c51f0da9214e43488529f0f02c409a4f85843a0a9401047d580ae1f527c1c34304a9005e00b85f290ab189c21bc401086d1dfe3bf884310a93e06182839e9eff0e1c1cc82cc9efb01240cc4f7b843618ac2f94f798d5a1d023bdc0850ef621a43a14f778d5a20b27bacf650fe91f562008437010a1f5443387409ee7117c2298c5e9ee30a8c1794f6f9a860c7c65d480190ca20027b6c40708e600fc213486d878e0fba39bc86d0e6e205c2e74f6b874e0fc27b4c3a90df53d9e1ff84109ecb219c3ea4f6386862d5a7b0c21104493d7e033809c9ebb0a4414b825b01393d6e4bb896b035625827acc3af0df51eae1ff85fb08b21042019c31f0bfa00cc113436f86de1e1443387aa820705b40cc40ff81fe00340814f579e96173a7aac3731d893d4e0e783d3023a07ca3d6c3c70f593d461d986670dfd3d3e1d485970b623d362e88f4b87e63d2640d881d0f89067e2c985ca8337168432e8eae814b066c007819e8147029400580a28e530124211472780121ca43934f2d8c9a121a794c5d11e331c3c717cea3102938461f387169c1f17f411243bb88123ca203ec05300ae01f4707807d028e014c708807d00a6015402b804f08d23c6203ec05500ae01f4717807d00ae01446ed804f027e01f402b8d191a360eea05bc0b705d204ca1ddc1f71e5a1e0c17482ef06aa0e7c10683bb041101f60a3805500fa38c402784429e8f0c341cf4f458b4e12da79fc30506b53cee024819c8f5b0ea41f9455b9e5e1eb2224c559089101f679f814700fa04fc028804f1bba3cec796835703ee18b417882590ab63d0e38f820c8ab7397c51484090892288c2ad868b0e2e28aa79dcf3f028e01440278f3a9def074477b4f4182da071238bc6f10e2d3cfe316804f08d23c923d7c8430f5d110e20484429e7b101c10c804b00413cee09f87831bb9215e15182cc907b219c41e47318e62215a79ccf2f105d3cde307804b08493cd62d5820e9e67204c3e84f3183ee06fc00d81329e5f21a43bd4f2d83ee04e2795c3651431110e2ac846908853ca62ac8469088d3ace0b7839e8f0707dc75947358e6a1e0a05ec1d701793bde2c7838903c91dbe77b876e9e4f10242214f258812111278cce0f08123c62791c6291e4318b417a4f1788123c5a78fc22b00413c3e787876e9e3b1a1417c4f1b8e721dca39fc73f0edd3ace09a801b037d1fc675987f0800b185c00242758de209d431587169e33383c7058f178c5a111278ac21b04e93c4e0b981be9e2305b40df47ed8fda3c3e43d88149e1b06440c580209e170a8c17c4f0988121122783cef90ba13c16204862d08913c0e10d862d04e91d3642f874c9e0321ec3f6475f90861d7a41dc85f10751f3643487cc9dff18b4139480390f6200a77ec767102d1ce639c87f08f2b21bc3ca473f8e7e3bee40a85d09df33ab440b4ef790f621aa77aca131de72a3410189f69de31f4440987809ddf0ee47694005800a00042fd84110c7e3bb63e68869105d3bae0e981d702693ba6323867a90f321e435e4ee785460bd2772c2a30cee08b416745ed8bce17b43534ee38bb617743534ee18ed621d276fc0bf1dbb194c7694edb8d7e21e643c887b10893b66763865f10e61af4424c73910913b1e1d88ec69daf3a8c4354ed5843a087c1cf4ed385460b4a74dc68b1d353b4639c875702911e3e3df876790de1d9a3accebd07dd1cee39d87588e4b1c943c782a09d9f08a41de82cc8f4b21bc3d24ecd881610342c74ecb8a2a153a764c65f05813b1e2d28ec58cbe1bfa761c3051d830a8c1de839e9d7f07342d281da9d7b3ab43df4ebb877a0b4a75cc5a50df91ab643387848d571aac2f286ac8277043475341398272004c09d4eb7910a1f1e1f7873d8e7a1f1a3d0c73d0f41208639288210bb13ad6758870e9d67212c4404eb191021e76425879c8f3721ec3cd4eaf8d7a1bfc4238ead90de21b2755c7bd1d5321ec3b74ea78b82073c34583d70e1e07cc752c8830eeb20743ba4ea390f621e2750c0bf05a53a7e43c88810e7e1ce443587f10dfe15ac2684e9d877a0b3a74dc3cb0b7e1c3c74cc3f31d2f21e443d87bc8ed71cec3b54755839a03240ee81490ece21bc3aa4e9589ca0fde2d985d087eb0fdc1b983f49d2707342cc83a703b53a460e785b7079207c22eac4830961174e2ea85690ba5) (ReplayFast.packedGroup 6 0x38a27c1c305065d3c161868f768fbf1f7c7104deb855617ca433c6c10c21219630c85fb1f751f7e09080691e0902ce32780b3055904866ea8e1b0e56112c8118e2320161f7c3c68e2500ba0a440908e0910ca3872090d00b0fae084c02e84bf0802019c7d58f830242371c0f380a91f3607046f5816310cd408e70d82910e56388c710844b00d6119c7ee806b1c4a387c6e3861b1c4a21bc3e6882f0bf618e435b90051c5140860f3820aa03f12443d5501d87c60e7a80dc067013540662fb86b90c7140163148f089e63017c43246438d5a190a395c72b1ba921ee7128e1f200a371a395c87b0e5601a44218e231e62388280bc18d02ed40562fc863e90df00c443750138c0a104a395c72b1ba91f6629d84268e5721ec711900d05221f643a88b6082471cac091487ba01a21ea808c30702ed218618581768ea3218470e472b8ea21caa807c58509654016018886f0c324012321c82d0c83190c2eb8640a01b01ac7934fc18b9207fa7dac48501793ece397878a9f5b124c7b34fa79ece175c21b47d9897e3882090c05d20161f643a881210152371a7c1c1431b8d3d567768e0e9e6312fc5484f2d816a128c796487b90f6388a764c619086d383e2fd863c90f738842298e2490df124c3d548698c161092433c02d0e4d036606c80208f0f048c3c3825290c338941408e1a90bf18ac138484b8676070a3afc75f0011210e3168446905716642e741ad80c206b2414c61b1f59209e22b8fb28f0b09fc3c2475587621d52208c3ff0821209630d8f82903b0ecc7d3481b80da3cc23c1c06d0f0509d610d827490270ecc764480f880e203a312c3430c4920460318fc0901b10047da48098422383a3e4c5971ea9076e0e681da83db073c0f641f3839e07ca113c211044d07760e681dc83bf07340ef41f5839e07d20f8c1cf03e107be0e781ee84af084c12b4439880210e2129c21304a51dde3e487768edb1f243b6475b8f921d6a3f5c81d10351eee40e87ea85431eec15047338f761cca3a3c7bb0e8d1e8e40987a28f23204c3c8472f90261cba3eec8130fb91d4e40987528fd3212c3f447e190961f823abc84b0ead1ed643787b48e5b21bc39647e790de1f9a3f1c87b0fc51e9e43d87a68607210c181480790862182240c85f09011fe642f87f88e9721a43a547b390ce1eca391c8670e45176641585d88fff20a42ec47fd904e17623fdc8250bb115ce40885728fcb20342b947e3900e15ca3dac8090ae5146e3ff851a8f671fec28d47a38ffa146a240c7e309011e463f2848086ff1ed41bf472d8f660dfa181c7a306050a863c882a080131cb4004472b8e560022391c72300111cbe39780088e671ccc004500b8c4e018c25f84369fd701747f54fab80ce3f727d0c0631f55111620484449f1308647d04f778de63e22112c6030449215603188549e5b102c7964f538b823d4a019c28700651ca62038728888701d422143bb80ea0eea05bc06f016d05de0ea81768dab1bcc36a42ad843a0ab2138c21b04e109be10d826e890f102c24341e583a20792121c2190485090610c8240847b086411e423f843208fa136c21b04d9108e20384228853101c21446518dea1942223c409088d0c4610f83108a531034294423b843208ea0ffc1d303fd3ae61da8eb8884b101c2124421880e1082781c0771e053cde2038f36901f12a421242d787260e341ad42558c36084c7bb825485a30b441c282d68f6f15cc1bf87b7101d40260358f24a00f18a479250059f8a10da7eac60b1fa93b0e1ef8ec28f6f20743db478d8f761e32432c28110c9400e24284b6882300c406684108ec71b2c2a5834d0ec53f4e00681369c2300fc2398360900b1714708436f85020dba3b1c1af0dde3f4c3b1454f8ae620142a74f8385023e0c7bbcf770c7d3ee67dc863c97e30d142a58bf0a00300ac0434fff8f1e0fb229ec1710b1d14de29e85369ffb0efc107441387fe104a7ecc21304a92196109861b1fb1202e0a08084900b2014432880a9f7b0ffc2fd8fbc9ff701c47844449881218b42244ff980ee3c1241ac747106a18f27f3c8350e8d3ca63c685d90f7620aa41fc64510471a6c2ec883f10d2208a77fc05f1dfd189613f80550c4a3f9a431c5b51e51001e30e86450dde217443188690f76208c3b185d9000e06ba41cc86910713fde30285310dbd1d3e433874e9083217c4204ff5803604f27f9c03b014121663c686df0f7621627f8c1f703811ec643d87b106fd3fbe07b81989fdb0efc1cf4feb8c3e132421b4fe980760272375c21b0dd53f9e7c186cb0dde3f4c3c64fe58076026a213c407084d3f8e2ee86a89fc30e4c1794fdf84ee3f7601c815901353f6e01c815901393f661a082549fab101c0228fd49f07084c7c14fd78bd217ac0104fc188020d347da8fab1f821f727eac4af08493f4e3dd88628fa321a441185d884e7086c13947318e621f4242dc86710b53f4610980551f0718947c1408b8c8e19f2044c0890002022a7e7c3ff0056104a7e6c6470d513f2e155839e9f57084c31382548f0b084c1a082550f0a219c3a0808886df0d04191836f1f553f2629d81989f8f07841074fc58f9a1f5a7e1c28b08ba00ac7d94fc190261e2a7dfc58109613ef601584108aaf17dc31f45538aae154c2c74fbb8c7e10dc7dccf6510593c5e03b8f169f6f01040f08f8c8fb7)) (q (ReplayFast.packedGroup 6 0x34840438d1d092a051c22f80d700060212043cd2119ca08943c0874518ae11bc2f584491a32115c04344498776111422445eb9a4233941128f2f105e180c62b86130bd6115c68c8fe71a523c96359863a8bd733940438c568893331464a81411e49021e0438224810731dc692827b0b1a15f42078601092e12e42f582b919ca00f462b80230106117469040839ece1f4c3a381d113d60324041805700aa014c68c8cf3089233122f5c57d0b1a103c25c8c771a4a0e1c1cc82d30bd53f9e23490069e4b014c040491383a2074c0af8208921f112c22f90671ac123b609f813491d316dc87e46279fce02122f5c497146d09ee1c3839905a616340ea857d03ae074c6928c7711d2339415c827b0972101c010821b0bd623b4679890f04ee3c941128d190ef2189c03186ad04a60b6409e8913023a3252487c21b19e623dc13e8d2084f7339415c81d503ae243c24a84971a3a345420380210436178c679842508e2315c149827b11ed23a663b8d25070e0e64169858d03aa07442be81d704323cf489580210972345413b8409092e18040188d19122223a40648899225a24ec7b380990fa6315c3a39126a25b113c690512b83aa075c8954f7983ae074c09e8eeb05b204fc7bc512b847e08642f08020a2530f241f8490f83aa075c487891100413c9679284670525449e02b8084a24b0d24170512384b60974784512181a60772335c66b0ce217ca3f4c4d90b2a034c0ee87e9222542b62cb90aca23f0f141a783f10f831ea43e0511d8dea19342c7511b843a086c1795119836606e401051178b6a07342cc87b4a22b0aa417c51138b2a126a888c29b021e0f5434b8eb4a21f166487d510d8b3243ec885cefd0b9d442627385b3220f166487d91059dfa1742881c5d3220305243adc75b103d43fe07981e4a1fb07cc161cf0f0b9d0afe1618375057d43ee1d880c903b943e628784b49b7f3a1c6df84511d15022e361808aa1b70f5c86d50f7874a434284fc3850702096c84f42fb80e2157217bc2fb071a0bda7a8c5951e0e3d4287ac5150fc543ce12c835ea1e30964877c2d705e943b61f78e970e1943ae11082bca1d30a6c40e50e78a4a05da74fc5c307ae04342748e9ea1bb170c1eb86e921b921c6037826c8a6714cc43850e58d1a438e1eb85c30e1d3a7e3458e9f213941de172907709a143860bc8332a1bf168437f50658536419286ec1ab0e22436e75281f49e3b041478e50d98f621e4c15e50d78f3e0b9286ac60d04791e7e3ba879ea1a71e6c17250d185360b02867cea3213920062d08f50893711ec24d4533900214ca866c2651f39432e39787fea19319cc33685f2a18f0f2c386509d8b7e4272862c3af0dba1bf285dc0e72175430e15183e705f143062e083d7213942fe1b583eea17b1a3438750bb81b6008285cc229051d42de1828332a16b160425b50b38c16109a858c7590df942be12f8358a15b0fbc855cebd0dfd126683a8498a15311ec24c426f8c5609ba853c6a107ce0bd403782f8a14b3a8c38750a384f638ca850c265213f04ac179509d8d161c3a84dc60d048142661da85a50ca61bfa84bc229066142561238350a12711ec268509180de008243cc68d10f1423e279819aa11b1fac2e5508b8cea03bc169487990f21c3a844cfa50579421e1eb870d210b3a940f950838d2e1c3a840c70f0fe2134283fc393059d077e05f81dea0fb0f6c17c507b8dd21c3283cc12d05f141de3d087f28fd31fa43b450758f7621d2839c8730fd2126a11dc047047541c60d0835ca0df0964179506d80ea3c9a835c97312ce04744b05069807a08fa811c62704a53fd60379022839307dc0368ff503913fc60368ff0810f1e043a2807d80fa021a1bfc61b00aa12ec7ec8301079a0b943ce837e90ab13a42798854a0cf01c480350138a62404a3f2c7cd00aa084c01585fb0e4e104c7b3847f0b36134439c87e4901f183c237880e9eab01bc7aa50658f621e4c16048559ece3f1442a48358c1e20d2831c04302c141861388ec304e5417e55684d91579417602284228fb311943ec505b8bf241660138826a0af183c02584288aab186422b80290bfa1552405c02500a2202a03ec07d0111210e2ac8465108520d602584268aab20d404245518aaa15442c7505588c6203a829c5fb20a53ee630a86b7097a3ee2407c045101d414e2098f670b36145424d87e90fc9181e1908606a097188401281412095181e30382269f5b18247d650518c3e00940a384bd0fa9413e2418650a09b0c141ae504b85ba3de60428f7904a541263168270a08f3f4c04e504582be028a821c72320831d2406b4fb99f7210da81fcf671dda18f2806c55920193ce601b844f044e3ce47d1503d860a0f7c1ae503b8bb63c9281cc03d014140de1de8ed28ab701a40504371863e00cc2ad8370a06b13644b95033807a0272818c03d05a140be139827104823b0c11f502d8c1e0902815c60f047d40a601e823aa04f00f404d44bb8c360a0c12944b5896a15e425d50258cea1b22811c2f1201718ac78a4f5585e2217a6eacf5510dd21ee1f0835c8fbf1864417882d0f9a3d943d584dd086d1cae18980a482433754711872b0896048403487df08e621ec71247f58062124c3fa4fdf8a863e9e2e787b5102d1fd627f87f70fea1f347b28fa690f7017425f8e1f10f63f7c4324fbb8d6e) (ReplayFast.packedGroup 6 0x115c69281cb18da118c3a187410f9a3d9421b84390986131c25f8c83044a180c8298c7c88c73f2463d426384c611260128c7684c7115c30c8003009e119468880850e823d9421c85410d5a01ec03c81d319e6212c7d041a58bf63d9a045c00500060e641c78ad71a32022c16c82f304ca01cc12d8d2108021194001804f1a2217ac04287410e9e3d9430c843904c632446398cbf0152047c0d281ab11f61c8a131c4650006013c68880850e823d9430c843908021d3c3a18211192a31dc66280a90e4e069408f408b8006022c03d829304c6119468885eb000a2b5c69086190faa11246888d250c8e1aa435886c30aaa1d1c711408b8bd600142328d110116112656b8d19192a3484694861509921f52045c07b000a118c2f58f7f0006013c2328d111a4a191c361844915ae348468a80850bf61d0c3e68f670d5212242ed808a88c734444214005800601ec688807700e2202c1498843000601dc405838f00e20e64179800b1a22349489880050c4233ca002c4630009188669485eb0006013c23286210f161d1404291339a42117468a46218c42094c825c2dd1929202e1c7800300e20e6403b82f3009e3444692880b226244b46948d1519e632546908c7708ba412a896c463225944c632386290d861aa2405c00300e201dc03a8d1119e632546908c77198a347422f880b0e821ab43ed8d30a25f3c1c37f512d894e3cda421c1611085344615b8d1118ad0ade15b8d209f5b010c7d6512b895e04027fbc04911d91cc63988ff68e571cac6b84fad8c1a0b2c11f458d811e1632688cd2104ee3eb467982811a213eb60348faca24f12ac7c54fad9fba000a395c72b1ac11ede0058039000516360ac800283d716342be84b30006019403584651a3a325463b8d151a3212fc7d641e983d207ac3db505187320e1c0e881d701f603fc02182cea093114421b415b82b600e404f4fd783aa075c10d807700411dee30480370ef63d827e4c28b01113eb6249844d138e023c608478785ba188426087869e43170c0f94dd5827e04e2487c455121d353e023912a9a8f18e4776886e9a5b16941da86fe970f347425e8d18969f3aac1f84ad79a42115c68c49a796c22d1408e8b02920301dc82448ff8f7e0fb247bc5a50dfd23b60ea81d11f9123963b688770dfd210e23289628ff3115482847cf82ae04e23afc75f030d1df63d8881488e300f401740878c1600fc23880868e9b114c22c8d468e8f12fc648472b889a353a301c025005631f22f8c1d103a608222f5c029004a31ca09ec399071e075c0e9813d1e421112040c7430101112630584488aab015c2aa4449894e022a223c057087110860ea81d1008e066203ec6471ef500be0af809c800b182c04340039a4200bc00182b718ae00f467282871a21000e690802f0b1201f40118c7700060e641c38005089617ac62b845d08be115c68a8d1d1a32012c25382cd19ca108422382270f021d1422485e50d8e19f22f5c03f1a2a11644898d1c806707540e98559038100160178c770b1a15f4002803f1226345468e84b30926288404b8a8e800b3484017802318ee315c00285eb006634422f5c465010916262fd85fd1a2a012c672437f8c2e18fa13dc233059900ce3a288330e863cbc3e680331a2a17ec4378d1d0c7e185430c8d291fce3462019c04b009233940198cac800b015c02a80531a3233cc662862d10860eec68a8d1d1a62124c002407d805e008c6908c7700060e641c385f50bb6182c3068d15059a3394696807d04f6315c026845d06fe14ac20987d30e6a181c688446583a2074c208c13f04110dfe6908c5708ba33940e8829706fe1e04395822686ff07443a28f331f5a3d9c68e837f010a015c0298d19077633121bfc41101962b2213dcd2d19ca34541c381d10afa0e542c4803b195a14fc19b8531064e2d3c56b8b87012603244d3407d99ca345469683870afa0e542c4828918ae00ec656853f066e14c41938a64805f075c0ea827b0042102468c802f1a42000c1128d15089e244c62b80570bf631dc018807d0a56104c3e98747056e075c0e9880b010a23b464a407d805e348400182251a2a075c0ea827b0042244c62b8c771a5a01f415bc28b1a2101f62048d19089e244c62b8031056e32b403e9012856f07540e8819884f7000c01782251a2a348463b8399070e0864166827b08ba244c62b427b9a420864672821b19e609f40e88913052623fc47b88e50192034c449850312010896305846f010f129c212402f9a4231dc001839903aa072c1c381d71a3a089401082190436178c2f882cd19ca33cc01785fd0c3609f413d85eb010e18f4417882d10663cbc35687451ec2089c15b82b1088e42cc7b6846518ae3464828880b06fd111e29d8cad064e34b2043c5e3010e112c22984271a32158422345eb8006075c0ea82250042178c2f883870732086416686b10cf509ee68e8c770b1a15f468a84b308b23754358867c844b34746908c77000616342be8407081217842f78d150966346422c8493127611dc11286b10cf1089643787cd105e1f3c3fc8619092611647078277013604fc0a984ff097e3252043c1d503ae3f5a041c5e50d0101f63e9874700f9000e13d80831a2a012c01f8ce518ae000c1448d20800709ec6928c77010634540258ce5057200fc62b8023044a1df43c0874d0e8a))) (q (q (ReplayFast.packedGroup 6 0x146a181c21706050a8610a82a08e4b08543924481880612023c8c4030f211cd61d887348c07170c301458987a2162221cc3b508711e2e03190228f0b16748624781806a404a3bdc0490fb11de6030880c8ebf1d647ac474f809640aa3a6c04b1f111d2e8608e2f1d291d1e2ca84ef0ba11cd62d191208e17168c1f8878f22411b0e0c881e48d330c147ca46218e7a1eb2301c3d70e1917ae1da85a50ece43840ed458d84b23e722c4c5bb20f515c62e18ea91d4607c41a2870c8633168c18c45558b6a173a29bc5370be61bcc1848ec08a6f097434f8ee68a5b0ef40e880eb1d8615ec0f244f38b6220aa263cea30e1e1c2c2b883490f61130e1b483f4897702a4016875e895b16dc2e88863102a1a147548f8f020a07ca255c5cf094f38bc38644a187be41ba247cf490ba1122e1c9838304520b3a232c2f505f202c48484463877a41fc1984449877a08a483f9096887316940ee441389e60522192c0490a6e42ca18cc0cb03b9098e07583c104523b3c14b8393011a024c12ac32f03123e12108c3e91f8107ae25084ad0b1d07a60a78fb68397191434c41a780aa12ea0bfc0671e8101460ea81d700a103fe3e681a481170d0412a4089894e19e2002c005011201ac236808a8113001404480ff011504f63a68d5d089e352a07fc9131a420224688838f00d20e6403282f303a6346468e8c9508a612fc4d38bbd163e023408589be81173f6c0014089800a11cc23a87b70112163469281d103ae07ac16580f8811307ac225815919ca345401b8088800b001462b40178032005a044cd111a4a07440eb80fb01f2122415782cb19ca18247b38ef11ec100ce4b4818512bd001669280050066112c7ea9132806700cc69040518432010c0104033800a01ec69281d103ae03fc204803300a2008c01580291fae069c224810101120b2c7114051800a03fc01980511a4a345468e80898c164152028c033000a344469281d103ae0144005804f1a3a12ac8938101027e0abc165808880a3014401980ff011634446928399071e33cc68e80550c3644c47bc82f28117014401980ff0812001403d8d1107320e3c17a8cf31a3a34a402a808b00860a4c234813d20962d12045cd25095634440ea81d103ae449c0108101027e086415780898ef63392028c03301fe10240028fd700860144044813f00ee01ec1cc838f1dd60be414b8900811301dc7f38d1c80a3001407f84091fae01046568d1101fe00142fd803301121d0c3e68f2f082610247eb80430bf607446728d1d044e11a40c289e88067001407f808b04c6002c02284390086010468881cb03a2074c6728d150b1232b410883ff08c6325402880850e861f3479787ab0826089c019848b091e14b41928319030a05fc66289db0e4e02b40f44463829e074c7c3443983a604fc0a28f871929098e04580ff081200146888d251fae118c131843908ca130c042446583aa075c0278055004208646714439800a022c231826301fe10247eb807b1a22088414984c7010a014423242639a4a07440eb813f01f2098c778843888cb119404244c79a4a130e3a187cd087111960ea81d7009e01540108c93029e224a231c0ff08123f5c04580051a2207440eb81011f160abc09f846310121e043a2808500aa01440a78c9288c734940eb81d102020b2c672408b800a022c692444999d60a547d640ff800a344469281d103ae346402b80ff011602143a187450f9a3cbc4198263087204042c48fa28873122425584af1a3a1eac68a42639a22349415782cb10123392045c1d103ae022a07fc0571a4a07440eb813f01fe008c01580fb095e345207fc13f1a2234940e881d701fe03ec89380f9091212bc68e82af059634543d58ce50fa61cd440440ff827e186405f8d110396074402280430b123454672826301fe0abc40487790f023d94799843708723d9c23d85b909ba414a131c0451a2a162430c8d111a4a12242558f671a3a1f2c3ef8f651c1e13a421b41a7895612bc6a5408b804600ac0148d1519ca12bc1658100804f12bc23b40058006022c0378cf30116009c0028ad71a42112430d8003009e002c2328d111a4a02143a087450d5a20cc25d81a71a321f545c3868f044a383c68a41a78006013c30d846500da336c3c28d3e804f001456b808b000601b40378005009e119468884c3004e320467d8ccd004a02143a086ad0aa9009e68884650006013c002808b00de01b401384c30016098c30c81051a22074c01280850faa1d0c3a086ad1eca069c66084bb05b21f3a0d3c619087216e420084d51a4a1a1468881cb101a15146858fa1034e1f9426340278006022c036806f000a34442318027098735846808cd51022360a013c0050116118c001804f0016119468884c30f161d140428603004a009c4768c6e89873444002808b08c6000c036806f098633ec66685558fb635aa261c003011601b4037804f08ca34441318025010a1d047b28cc5101a34c2231c90f1ae2115c6ae4263990e31c463a8c8f08ae2042045c0051a32022c0028003009e002c2328d111a42115c30c826308c6009404287d50e861d043a2874b1eca20cc64a800300e63494306800b08ca02a425f84c90986334466d86470c561b0c354825b047e0abc06b84890cf1130e027880d098635e40058d25098f08946ac44c39a2217ec7d144638c32) (ReplayFast.packedGroup 6 0x73c754879b068e1ec26bcc5c31af1131e26382e09fdb1a14364473b8e76052a7f3c86b10ee3f8e2b887c69faf019404f4fc984520cd27e0c65f05360af27bcc0f71ef13b4676887729f6f115c73e4f9584520a427bfc2ff0f613d061e981f29e6b07541838ec08bc704c42f14f3381662a22737c80120ea1c4a72ac18f21fd393e6ec88711c5538d67d581fe9bc30bfc110832e9983042c1e98cc09a3b01bc09b4d0fa1ee342e3cb876899f701cc1384cf38b5a163a66dc189031e008264ac78f07e5323e75583f2979f105425a48ed877e3e52475ceab03e502ce05987158e322afa389c5a10cce336a328c6510be517561e383c9161d127e1de839306560b32059cabf1efe127c05985298bb63f8a231c2451e7d02ce55f8a69093e1c4c38a86850de2118c77488ed179e1bc42b18565041a323c0e988eb1e6a3b342948275052a025c048847308ea175425884b50166121401083071fda03e213acff504ea01cc0ff4529841a074c13785291ffa3482294c309060e14a42258ecd223a17cc51f86290cbe39547388e6f1cca390471a80630bf220925e7c3a91c5e0fcc3de879b174a2f3c14d82e5021e30fa476c685060a0d6c12288ed0aca323c10785ab03a20efc199839f03c23ccc7dc4c8f87522e5c43b873d0f5a2dfc6418bc098f70ccc1988421073d2e5e6388b971a163d02476cba5179e0f1c14d87ad11da0b82231c7151bc22af42b2846298571bfc35e859d09d230da231c20d03a6118c1148c2a88c70ef442d8331066a118c16683070c8e19e40208fee98570ea471783f30f7e3ab41de86850de2323c6798cfb1856194c16282cb0dfe0e7c2c8832b1a3930ae1d483f30f7a1e6c64a829918f630aa67dcb4706d22eba647c26f077a1bc471f8e471c56083c7278cfb0cf20b1416585ab191e0e7a67dcd0f075238bc1f987bd1c8233ec35c8c931c7a0a6423a87b11b3e0d241418b5a9c9f191c1538c9319f53786182835d06b618ac03987b704e1349614c839e98572fdc1b48b72929b091c1b48e2a893f127c7bf8abe92330e4c1c283991bd5216e1c983850661178e09780208bbf0c2436a449f957e29a461586a3129a0f9c378871310b619ec2ef85e10bc6105c30683350ac615946928919093d36a637f859d15612466148829705e2246224fc653000a083c0c485290b56063c2c7849f090a008410681311f6d34961828ffd0661216e55f8a69185625341f386f10896216c20b8611157a28fc32f8d251ce239bc727820f0d960efc3988df7065607841cf84b51b9a0bb423a8de1028236a2398c7310f01216e55f8a690e2630ac35186a5129a0f9c378844b157a28fc32f8d251ce223ac7e082771a4a39047378e65041e1b2c30b837f077e16ac4168ecd10b617cc376830906860e7c1758e349f83349410783bf0b563b342f983091a430cc41998047047d24660bf8d2091d7246476a8ad7077e23aa615c685129a0ea433f850d1f8230ac0cd8b970cbe39727e3c65f172d3f0661a8c8317493ee625c846f096d25364a68f7e95d316842d28ae89f170c1c010494d9f160f9c378894d0cee3ee24a6c6a30d4a1a144a64fb9841e0a8c1de81d10b5603dc76082d5191f0cac0f2494d87ce0ea43788c8f0ca600147618f9f129a257449984e90d7a0f14640884e9f6f07fc80d81c500ea11da7cfc3bd1d823b5418485f29f3b16842ce8c309f171a8c352868505460ef41f386f11f1619e411a83351f8e0b327c5c2a3077a0ea481b82cf20a2086411a8ec1061217cc4a6895d128a13a40cd4f899ea60f4c86b434785be0d1c0f648e5876616944728c6c9eff34441064f798b5607927b0c0bf03c93d6612d813105ed1cee39d87c49e8330c44008b9e9e730bd476582f89e67120c24282ac9bd73b546f5839e9de32fdc0868b1481770f241e28b14816702cc15680bb096d3bae0218f9e9c5f0f1c7174ecb80de09ca762cc83154138be1e28bae9b070c241cf4d79821607ca6b8c1ab03d9243e4878336978f35ac5e3810d161d35ae085810f16551a0e3418b729ac3406c1084d5d905a3d947f54d59808a10a269fc01b038934c603282109a5301a41364d218422083268ec1e5041d346608685c103e531d62d38c749a2b1a14688c5c907d21c5a685c59d1d8934060c981e499f70fd43df8ead19e70ea4675cabd18e22a82671c6a50be5336e0668cd589ba126a3ddc6670f7533460668148999b0a9c8274cc5878a1d62660c5bd03e532fe1e481f2995b13a435e4c95841e324e1e080f705a53246351904e991f083c643c3c101ee3b4a641c3a91002207443b837919031cf41f94c7d87c20e7a63dc10f05c931de0d585bd03e131d61078c73877a064c07b81e498e3197486f4c6f84620a5a636c5a521f52e1e20b861095af3b1c2d28ee121f5269e2f9826706b5244e11885f2921f0e4c16a48fb8f6e0e2c29b47bb819a0b023ccc7bb0f3123b63cd87bc90f70c1443d489384520a5a43cc3bd046a219615182ce90ab1a7434f85f28feb0f5443c44f989f221523efc44d0fbd1e1e22687f480b7016c3c3484b875242b23f4c3b10fd1210e2298fb88c13182479c480d889e2192405c3d521791cae2d88eca86ff17e41bf413d827a1caa3f2c05720911f6626c91128fab16fc88847cf8b86421a3dbc3bd212d1e8e20287a28f6710143d9451b880a)) (q (ReplayFast.packedGroup 6 0x1e7e79f8d79048a1e7a719c2871c6542961e983d516751e7e3cf82de9b2f051c6cb50a387aa3aa46bc50818b923b3283dc10f0291415620684070a7d36766ce8e252146369a6cecd9d05060a2470d483b8b7e4202418c83b106140ae1109156a047019403482f29f3f42bc52a4ef18282367a0d6c45d0a9606b26cecd9b04fa36726efc42920ae01141664ddb877a08cc89d4dd78bd217bc3534dd5877a08cc8a24dd39fca00ec00a81989b830f9475d4319876a0c626cac68521c51c561da8ebe816f1c5405b8a8898af148c2ef40b787f202da61fc3d70b86415487140b7816e451a15bc2b718ad02de05b871b0e3e2afc5078abd02762aaa5fccb1517f22fdc7788ea6816f02dc61f820303a6086c38f871b1b2a2afc4f98a79157a2aac6eb8dbb87a2433a6cac8d721ad34c62278dba987f02dc61f871b1e7e34c455f4d6b87ae3e7a698ca79141e0f3c7cf4c3f816e0a8c17981f7187e34961828358987f02dc1018ee70d0a1c7c38d8a79157e0f4461f89f31a4a2aaa61fcaf9187e375c2df90a49a4b433c6eb4bc780ce34c2408c3b50b4a408a341c86b1d461622208c039013509561ea9112816f1c545448811016e1a0c89a8229052e08a410d83bd00d244dc78a85e908224444767839304a91a0e05b8ddb040627ca0f6cd951b82051c6ee40b7a0f6204452a813f04120ef48a78d6b060a07441ae81ed1c9e0e7c05b8bc683db068409f820903a209143418b0507a607b43b9879d1baa325c69282de9ad70914136887100e629546e98d6b20552f1e5e38d951bbe3762727cc591bc7344c1458d229ba72d6c3418dd31c9e0d146f14d919b2a36440a18da4a0f7204483d830506ba04fc408914f20f6086c03981f7036209c42f4830503a60ef438f915104660cc28a8c13f00423e141cf858b22a202f4071850c8c130a1c304515198b2325c0a28d1ea29f01a48af507b848a34a4438907b14aa453c8a8902b9b2a393c6efc28b1bbd20467ca88109bb71edc2d283b50726122c76786532055213603381be90233cfc408884d14a9375e2d283b5077a1d944358ebf08721bfc0bc80bf0666194c1c982d2909b213438f871b157e283c8aa8abc909b29541018ddb14f21c7c38d8a27048e27cc55e8abf1b3a38ac6eb868d051605040a286bf08721dac4264ddb83ee29e438f871b1bb6091c70bcd9d1c560a2c7194ddb96ee2de434686ab229e390c1a08e16902304fc8af806700ca01ac52a813f0146112c8a88dd71bb2377c6ed8dd31bc60a04408515f877a3f947ee809b22bb08cc1978393059944de11483bd007600e489b4c738b5231ca8adc39f0b1602f28a7cb4716b62de45b983cd229d455e0bc832e826700340994bafa2ae2eba857cabd141e42bc55f51598b7a0f5c2c481ab20a9455e5fc8b1517f645561e990aea2a70cac1cf5151821e2aaa889c6970b7e444c7588710a29f444c7589074a29b16040ff514b877a08cc0c7832ea22303c4888514980ce07128a3c7151511451601c82cc9f3f0a8c1798ee7020a1a147cf8f20a287019c03281fea283019c80d800f038944fe13382f4a27b0be4179862b227301a41395111877a078406f8f8b065d43fe225863ea01701a480550c580760cd2857c68d1af23e7e75290e29f3b06dc857471587d61c52675c3e71f3d24ce64088768e2b0ea44998715157a3a6c5554933827e0c4c0598ceb0546444449982291d9e03c47ae4e2f8b76202a675c71519d61c0c3904ceb926644d449982290e2a0ea48888e2f07e61efc7568cea9d7704fc1064ceb99d603dc2d58c731562167437f865310b63aea499c13f062602cc38a813f01462af45138a9500fe18dc6d348fb87ca3b0243cc67310f11c5686282a3222207441de8313027e0ea438a822921fe3b3c16780f10ce619b47ca8f5d043602cc1e58f9d10d621dc39e83f1227224cc47d513987960a8c1de8229059e19b4339857111ae283c1f285369f3b08a41de8f9d03263f2238ac3a9218a0a8c88881d1077a44e487b86990e2a0f2c46b83f321ae1efc10c8ead1f3944e6862911103a244e46898ec2a2730fd43de8ea322721c527cec2cd059e03dc3298f9d0dfd44ee07882cca273289c53c8589156e44e403f8563152944e609f8ab71b3e158c05151138d2e444a88ec1bb06b94316888911d04523e5414b8069043644d47e48f15031e06242f480211f0a431289bcecf07260cba89ac3050f6d447688e8a5507520f2c1f987bd22673a8c8904d018b52340288eca27062604fc059911d0e322f4288ec3c707520fcc3e187572239449e2d084950dfd448683a8aaaa23b2a5403f8aab021e138c0a55113821e0b9a888c13f041d435e1828fef1d861bcc86b50ff8452096414850f794f20da4513477f8efe1b7a13ac5c907d209d2870c7bf0f59437e1d486fc9657427459550d7860a3b0c1ef86f5134d431606f8ecea17b1d3c19a50b584520b427cfc6a50d463e7a856c37507e5425e1188334a12319d4168434782160d1a843c2210661420e3528d1084eb09d4688507b84de344283ac5bf210541c61e48d18a0df0aa41cf50559d4a07c2829d07103e1414641a904f8aee161425c504b843e3e2a824c2671dcd3f9e1e58fe69e3b438c78e8f20a05702fc811c6ff1dc210e2809c57521693d862c88f609ffb1bd4153839e9fdf0ef411a8330868f) (q (ReplayFast.packedGroup 6 0x364415d8313027e06b410f8393072e0c24183820d151244d43ef87030b92420c0598d110d46143c64182e50be624e426385e305e608440f6807303c23b423efc221006a1c820d6c03517f208846c883bf03a20aec05b8313027e39541068a8911da0ccc198818f0312078c0f08219147e3f2c0d687210e0617240598ecd106a131c2f190f90a2207b20d6c9531a4d00d6409822117f236440d680b7027e083451f8a8911ae0aec34f830706120e4c10f813f10aa24e42f182f30d821b14641803503c22cac5bf8aa0806b0cd484b860f21ee09cc3758df11c7238ec71f8e3d1c82013c01a844f0c321f7c80c4939831e0bd611c8334835b04fc110820d10260c1c1cb8393043e2fe46c882bb016e0be40fe81f7147e0aec17c8131025e079c05b8939035a178c64182e4835b0bd40c783351e7a08bc01e8f3921ee1bac6cf86131c1a37c471c8e3b1c7e391c0b281ac92730be45c989391806178c2098e6f17fd204e5fc82211b220efc05b8ebb0666078c0f0895d147e204c203840b1272320c4a2881d8d8a12ca409c0b70442364475d8bf9077e0ccc0f181e112ba0aec51f869f066208640c4818f11da0744189813f0bc61b043628c7b0462183c25a8813172e2cac80d80a3053207fc799881d0b8e2ffc5f98c3321ee1ba47234c7b816e28fc19882190576395469085f316720aa41758021052a024421384b51d8a2a22615ceb70e1d257646b83bf066208641998189031e0aec05b85e305f2445417b82990042096c039915f0e9e07fc2c084b912ba28fa5fcc2211b820aea5cbc1ed1c9e0bb41cf4b87843a086c17a495d903a2a82409cb731cde2db2110c2bb1b220efc1ed81d104420c1472a8203016e1c7c38d869906660cc40c78189043225745c388130bda3b8c4d34813816e0aec5c383050662086472a88130cbe2e5c01082a9167231ec4d38ba78c1a349a5cbc265219a01b417b4b87860a17845d38d2092bb086418282bb027e257479f826504b23f940108b771c9e41ba35dc8490d752cc67d286fa92a7197c55e4845a1c60f5c2e190848f270be417a806f1f0d0d261448d9e84430aec1ed8d9104061c7c38d8f9f07660d243428abd0cbe08840c98953108a21ac6154221957a197c1d983bf05760cd4110895307661e4c43582bf1ec21bfa595c2f30f9e01a40f646519dc608fa1a4cd911f3e0ecc15d83db0e361c7c10180b71b52087c1c9839706120c1c17c82f5020a01bc7898abd0cbe385479c8349032619442ce86ff10d6254e754895317f62cec5c38c4092a73a8c5fc83d11a322caa328cb31188a3a9c61b43498cbe0aec1ed82f9020a0ecc1df871f016e0cd484b8221045e0d2443986ff12a61644680905508c90d263ab879706920afc05f81e50aea15e42d582e50cfe19424a9cb970dfe16ac2ce81e512a6119270ac5db0bca19ec7388e411c2a0d1453c4da99b223e7c15d83db077e1c7c0e880b711da39541988abd1b523f2e306867a9b53197c1d98d27215e1e5c4398da89f3f1c6c38f8203102702dc4098b089ebb097417b4d91827e36441074ed1a12e1f3a388c6e90e21395637a8fca9b2b0bac1ad4d918e3e44d44f98ad71579360e08684e91da22e1a68ccea31b2a0f3c0e78ea91d463c841a581050f620a6417c4c49836e06c40104baf8f9e01cc1794ba784b23cfa5c3c3cf1a310d2e1e885c30c060d2c0f84b7f8d8221541188b871eb92ce63798d82961f0104021833490272e9c5d2813b17351f3e17c82f30f3f18ac13941ed9b2207b40a081451b95131e5e3809c882716ac1df8e5485bf0e941f942bb8576104c52a82df226a2af432f83b305360efc3cf8d0111da131c05f86ff102615b43c9879521c2451a3cfc41314aa0b7c89a8abd0cbe0ecc6d484c790ee1cf43d68a8888c7457c19882310cf50b7e38d82de88271c6416f4349819a104a16fc2df157d0d1e1f0911c85bf29548b182de85cb074476685ab12890b7e52a80b7174e0f5416f82bb0406433c5c942df85760efc05b91650e422dfc58783b305be0c141ec869905ca3124622865f0b3a1bfc4398797210e3f02172c2df07660a6c852879f16722cc432f868d0b3a118c43586fe85bf0aec5d7829b214a0efc1d982df167631241a3865f0f2621ac86886ff017e16746808c4485bf0ecc14d82df1672197c34684c7222621ac17286ff0f3a15a4440880a85bf073c0858d790f9e1dc43b9872d0f3a0d2416f4b0fa2ca2f4458783d71f3d459609f8f428f3f042c3cf50538b860f5c7549052a2c71f54555516180ea0712867c7ad219e1ef27cec3e11f3931f61828c7c9f130a6c7c450af86620e7c11082990579244e0c988ed066a0c244894463a14a1e6c26382e108c62eba380c5a10cba1c025bfd0af16fd457e198860d1a41455e0668667057d3c56148829700d23c52889c65f0f26211488944c787aa1e6c26342bb857627ca8a8c1bb1a491da61e583f2857704fc15d820e849b093c12690ca857729541db83b5226a032414d8c6d0ed21e5c15d822106620c140e683b5226a032414d8c6d0eca1da43cb82bb04420cc417f87b1079a29e28a7c5c703fd451e17f83050f620f345f65145860a447289bc5a7096144d605b8a3ea227204c0a186bca223171c0dd81fea19f3a8c83a8b9a9f131a3c7c443479d520d1c6bc8bfaa15f2e9c58491551749) (ReplayFast.packedGroup 6 0x431a8edc205142147668ec89c309d6272a8ecc4f709e2304a253c5b5094d475e27a84fb13792fe600a8bf88ebf0e8c32f875e921f0ef4114890e9de3205c3b38ead087234b405f8ef0a3ab0ea432f90ab05bd474e35e8849103147468a387c4a39f16644af45338f0a1b742995075875a076a726ce4d08ba115c7244d718e7a0fd2648c3cf1ae12ba61558c908d33165c574452787aa41d21ccc3bf0d310c3e1878526870f0e640028653070e0b4a014c0291c4512b61eb84ac88cb2e1c232476380c61d8a8e6c597225d0cde1df8cdb20960cda716c3a71c5943de0ea90f69e3316d478c85cea3970f2c1e383c5176147261d986fca38f0ec40ee51c5847218427ffc01300160402716cfff03b936866d08e2d04fe38e28e1c5b50b6e16c459b51378a7644da4c9c5b50b6e264a8e0cee1100146fe0398f9aa37b1d9c21c80bf077a0b4c1c985ea9d4317ac21c83931d413dae1e48f6a9e83042c7a051bb902e17428c3c013001603e26d7d1870ba1356631685f2895f12bc6ac4b6b8b2a164c5b54dad9b5a113c6d74e4d9c9a11447294e779cee114473d4da39b4e36842278da2a32b465429f51b9a11a220a253c4a70ba138c62da90c68c4b38f46d28e311cc6189473051b787160e0419851b58b6a0f2c7a6417182e2066210ec219043946ce23b8407082e17ca8d8d05708ed46be1e58862a35b2c3c7c64f3987260c1479c51ab860e46a60c683329a030efc680507f81f608cc83f8da8a02f148480b51a786123dda63ec1d318f946962cc8754901b393c40651a3874e077210ec21d059d203668d8c591a46203468b476987521da28d0c8350969203602b880c9f272c3c7c94871a09a21c24e4c5950b2627228cfc3d711d146766d2827f1c612a3e27884f7151d01260248334a3370f2c4994ae78b3216542c98ae68e170ec438544ab8b6a12aa8ccc3bf20960ccc198821919b5465e2d584b0a32b3cdc19a519381d2008280bc307202d41a630690688107176c041519187920fca8c7c393070a0cca8c6c76703b935663058d58a3170f8c890518980d600f404f51879e1e07c2161c5b7058607c280ec6f1060a40728c2c1f702ed385e30a863c9b3f385c8c28da70502367a8c2c28304fe38fa8c1c06d00de34928c0c3bf03a23e2e76a8f8b073d45fe75e83f492670ea449990dea2fb16dc1e4917b8ba23c3c0f95179969e07ca84ac3cd212943f62db83c921f9451e3f585d28e771cec1fa4d3f802634fa753cea31d520a8c1ef8ea6a1ab1cd43c782de96770f2c1e48b3a8d771aec4404fa98e9e43547d484b491ef0ed43b38ead087223dc05f91469daf3b5c37f413380ca04cc04e517784b20b5c25051758c1a090a89dc22b22753e7e0068f9e974b16fc0878ba4a2e707340e78ac4a2e30ea41b287851d7a21b2758ceb105c53de61e08f788d8716a41e080f10d8516ee1e885ba9af30f546bc44dd9e36137237dc3df1e2508ee86a8fa90e9a08ec17242b187560ac419083150df545be02382cca2db1e1461b458d861616328b5c3a90dfd2fee1e783d717f545a614d83ab0e593f1e33a8c92974b1a5c26e47c18aba159a18dc7950e5a0c6c15e421f843e19747e3421f843e2e921a8c301078a3adc3e08350a26708ac8994ec58906456a75fcec51d7d459e11682d0a2b7169c25c915b096d45963068678a2c7006c00a8136a2b7105428744a38b4e163c251853ea28f194c168513582f214fa737c3b51cdd44ce07a82cc8da71b4c292831085cf0f6c1dc82e6a2430c341ad511f84b20f7c6b5432986020ca288ec25907be3b9a615c3cb1855149e29386d4a2230c048885113910a1c3a888c365223d43de379830f073d438600d80fa8e233aa47518ea68b7716ec38850d1875e31c2867c59f1dc21e12442c3b5110920c64188668910b21f444287c79b821f1a866c21904360a4226ec47b09ba1342852c22b01ea0b4219ec33d05c1421e09b81fea10b00e407d506f87aa44ca82ac86b0eca0eb475f831d1d7140b615a87b0a0330f8c38b4fa58d1e13427cfc00b026d3e1e1f091109b2b0e4c6ca4f61848a04141794dc1876a370279ec25905ae43cc0fb84a09e6705ec0c087328df71ee443b86fa9e4309941794f1d86aa0bca789cea91d46414c1c98ea685cf0a8c70a887d0ee23a9a171c2e706f20b8a778c65309692f3e2808bce9dbf0f548904ed18a1e388a762c3271d71167e1d6859f030a076a75bc3c507e138561da85a50ece3ab470a4ea787ae3c72737c3191dc231c263bc3cf18ed385621c8edf0dfd373e1e8909c9b93012c8164dc18ece3ab475f83231d7136c614c87b09b53010c020832e8283373c6d881411bc936461d282bc99c737247788dd898f71a8c6714c35836e0842619c62b0d4d0b061d282c097f3002c0cc4b9782060cca5bfc333008e0cc2595c1e106652576009800b01f9254e00e801101f115c61e885710ec925162e183d703e1204e1eb85708fbf0f5c79042e58b4e12e42c2853e857700fc25a42b3a1ee2a22110c57f03fd087e3338c3483c70aa40708fb4835b0acc37d40b78d0a041417b40359b22088401a82bb016e04fc10681ad060a02cc1ef83bf03a20ccc0c7818903c6078410f85e11a4216340fb81f909420e6c766421f8042178c154915a835b0f7c10d911b03ee3492059c1b7219900d601a8bf90442))))) (q (q (q (ReplayFast.packedGroup 6 0x16742e588171d5a1e145f0823906c2393a0e5c6450bc217d431184d50802017c02d8219039631346c086cb0ec61c143838d3b196a011c3c687d70fa2085410b895b0dee1be43be85ca8f1b0e441cb87791fd6335c64f806d02da3e6c0e285e304e20d6a3b1c6f11581072e322862308021bc431c882d1eca20f43bc8feb11b220843658cdf194a01b43b186e1184a072c5bd847505b231a413882831a111d8e60f844708ea31a2222c27f1fa1089602d858b0af612cc7d684b080bf1d8c222805f2406318c6b18455044a35ca0b1c16318be113c62e476380be111431d876318be113c1128c5c8ec7017c222863b08ba115c1128d488c773dcc63084571abd1116222805f1a36348c2298d1e888b112c221c05b2089089602d82250e9d095e6b18d51089a35ca02fc44b00be316402d885880bf348c12b844b08be111402f828308863c5c67c44438432183c044ccd319e9017e215805b0432345c3a7860f1b92482479b8835055e334c18986130c521224295876300be35d46c68d8b0d961b7c42886ad0fb6110c66e405fa412184c307878d0c76017c35880888f1b3cdc244805b0e9e0abc417882d10721ab43c686450d6619a23c6cd1f225a39c43ed844319b11d8e3b18d070c8a1acc418805e888b10ac658920084af102437a839b0de60e44378839704320ffc69185fb08ba111466985f30c2618a43c6804f00ea01c4035843f18a60d8c17e8c5118aa31ac633834d05ba084c5d68bab1762095c34886e11e511e36691845d0896316402d9038888b348c22e844b0c1a176c2fd83ff088a40ec027807500ee01ac6298c5518ca31a4628861b101e319c32282dd18d6084c365834d0bb21e3412b4c7f80b6028242cc06b2071175e1ae86ea80b7329c02d844b1e2e34da02dc05b1a3633842eb8c7f194e09dc10c862d19a618346a18d2319fe2162029c05306dd2166663805310b2190267fccff1a4d350e1dd8d1e99ff1bd437886b10d661a9c6954ce19a2e016c653821919c1175e63f8ca704ee08642eb8cff1a6e18b466992090bea348c35c863d105e1f346828d16996b36046a88d85196a1b2c8fc4d3780b6346a682c02b203d33863078ce099ff2e9c02d8ca70432338668d8cd38dea1bcc2048d588baf31fc02d86f50de6086430992090bae334c6b18d7d081218342f94cd38c2e34ca2ebc5d70d72348a2ebc2771a2e175c01584911ece1f3441786411a45072636286a680b7016c0e48c58999f20d465ec53b066507266918ca704ee1bd4379861908ae32f4203860f1ef607242abc5570c821ac466580898dea349c0448d1e99971adc69541c9994e32f4904826104ba1bd4379860f080e3dec22b8619105a3d9422385411a6634ac3bc8feb198e072464b4cbd9a2e17ec0158277104d32ee2278780997317ec22e8fce996717e4697422580960e6c1c48224996317dc2fc8d891aee44b46b44cab8e8a20cc320480f8dea0e6c1c886f10c52419c17986ae844b203c11282d2994f016c14a4c9982da15648b04c858b86436a63fc05b18b12f4e6c5905b19712166419874506dd1dee24b8f668ec733fc67c8cfd225a3412238c05510490dbe22e90008117015420486f50de6086490485f30bea0dbc6c2808b19c10dbe6c2845d1ab5058e22b845d1a91017e2fb8f2480b732cc691900d08960a3413b805b240e017c0b18d1b089e332c67c8d351e620d042a58789100e1bbc3658d5682c735b42278d5a80bf160c2c3855d106a14ac29d805f1a8a34346708cbd06de363a02fc389072e0ccc903839106b2017c67b8cc91a6e32bc6a181650ec5017e903805f198633f46558d09068a152c1918bd280bf0d0c02f8cdf194e333c2fc83230d9621647d0405f9e621e24403805f0a9635a41b78cb080bf0d0c77f8bd30dde1b6465d405b9966348c806828d04ee11c40358409089600f437a839b0b160e4437883970b0e08647ed809d027e054c17980bd0042058c0bb877b00be483402d405f87fe11646698cff1a72321464e805f1e62084c01880a91f65016e67c8c7f1a9a32646aa80a900b51dee307877a88e301ac806844b08e132ce806844b196615648364cb39a4640341468277089600f47ec88351ebe14ec6594fd98896478c6bdcd7b08a611646a44d7b9abe113c6a64cb3a40e112c01e839b07120e5c3078835084a14ac199824301de0b4c32980871a36114c6bd9015240a483c67f8cb31aee0d0c3658fd90646216280ac5f70bf248046bb80871b1140366919015051a09dc806520f99fe018c6af520d8c521aba806c6ad19ea344c7988cc71a660d0c7d08d1b08da403280ac28d04ee20b46918cf50c364054697520b8c5234aa904c6f50de60864203860f0be5481e30c861b19f9481669e80871a71480e6b18d5108a2318a900c5fb0bf2355a8ffc069007a0a3404f51fd89de19748e651fb8bf6113c7d151f986461cc2807c5a7201e14fa78ec3931e3947de3468862a3eb0f242db8f4c9f1304747c451f38766197c8e64ceb8de233aa8f8c5b70b2e45ea8f7c5b7239947b61dc8e14a3d71f148f4c7eb1055432e69685b908f6449c062865709a2132c02e84312195056e23a815a9f6300ac14586191f62383a8f3c3bd1d823ff435451e580ce3fca8f1c067005d478607684b48f170b643c551df90fa3ab469651dd992a3a4a8dcc5b52372) (ReplayFast.packedGroup 6 0x13c3a7865307360e2416985cd009612fc64b404b809e4824044862b00b61d3c329839b07120b4c16e804b00be17340ac901b0722160c37883970b0e07fc2ae836308e60892044c05b009e1d3c329839b07120b4c26a858307220224364809f0b9a0be41408bc902b2274464b810b1c6a2cb204fc05b009e1d3c329839b07120b4c16e809f1acd0b7602d804f0e9e119c8c480ef1e6d027e329805b009e1d3c1cd838905a6027c2338d1a813f016c027874f1e6e03bc8c4809e850312fc25e8ca2844b305460c8bef22b22c7a0e4cd2b097a346a029c05b00a6348c35c8de31451014e02780530ca6135402d874f0736162c2bd856520ae12dc64980ef01171c7c10740898d721ad46bf4053809e0e2441a805b1b920e5c2c5865309aa3cdc89b8332809f348c044805300f6013c02f86b91a2e34143e6882f1c9e1902044cd270112013c02d8fad086e345a044cd171a46014c01582fd009e1354112805f0bf61eac3e6882f0112072427f808b0d62385a0e4c08900be36241bf8e7081130bf402982191a46349c141860d0111014e02982fc834b130464d408b88121bd437982190c1a482c2f9405398b200f402d806b08da0282027cd2300a6347c045804f1a361bd437884110392319a045c2fd00a6347c0d285f708d20a04234805f00b60e441cb8d4105160b741dd85d706b233746838b57068a022a16ec62d1a0e11c46c640539a3e06942fb805f00b61914359861505ba0bf468b8c591c9e0ffc222863d10661d140298cc70de211a42ac8b6911fa2d8c3e886e11a65111630a86b30bee017c417863885fb013c68d42dd809e104468d409f807a1a1402f805b0736160c1c891ff1fae027c67e8c9b05fa019c16e8bbd134207fc0868b0a882300f4035846b18fd06960278d1b1a461bd437881a5039318a40e442819e2e203a0d2c219034a0a045d38cd28503016c67a828318b211ac0af9188834b345c0d285fb00be34ac30a863e834b017c02d882f0f9a349c7d68c790062069424486c709fd013e027844483970534208404f809e345c2a784910926072c3608d170a9e124469341cb8396089427f8d7d0502166a2a7cd23039608942a784ff009e10ac02f805b07360e24378859b050202fc16986f7007a194237bcd2708ee1ae4609459b8dea0e6c1c886f10d4e1aac31582f28a9f348c02786f70d62345c02f86190bf60a0464b854f0fba20cc31c428180b63d5463c8cf50502016c1418c5900ca166a37bc6f71a2d1be631586ae8def1ac402f8d230c4718642fd8d468c3f017425f81430f0d1736032805b0b35013e69581cb044a345c25e804f0b9a072c1128d2709ff1bd48b2404f8d62188c68b805b1f5a013c21bc49318f1013e68b84bd0396089469185fb0856017c6088477086e3d9c3e6804e886f016c7d6803118f1013e25e861f00be016c3eb87f7086e13fc027813f204d188e0e586c88b9b124435a8c2c8b370534813454f80ba12fc76442818502345a2a4d01f1dda186435c8e0e888f016c6c48fad19190a0614084458396347a221c0310ef50a0614084910926016c1b6cc791f5a349a140c05b03960894510427f99ea0a0468942398f9e34a20e5c36d08ea34bc69185f90396017c6278d5b047231ac8fd882f105a20cc3e68f650e8a09fa1b6cd230396135402f805b0de20db411ccd4505160a0463582391a190db65b48b650b2e16d42e58815102e3a8c75690c70e1a1c245ae83730dfe1acc38f8b6684ff18640158fcf00a6111c3f28f670a2a16e423d859b0a9d08e602d86f88397348c68b81cb047217ec358862300be344c3828639105a3d943bc827f1c9d08e62fd86b10c461354200805f00b61bc4707882f105a1f347b287790472312c66486f718b600ac22387e5197206942a485430b3611ec3f188150b9a2de437086c70d8a34f46a089070c8a1f4211cc6230d62017c707882d1eca1de42fd870504fe08e462c427f80b61bdc22242398d62015c7d841cb80be1bd437881cb04fe08e46aa920118661df211cc27f06da072c26a805f00b6110c3788e4f16ce47ec5b48b65105e165c2da87cd10c60dcc8fe8238888b1be4661427f86da072c215805f00b6160c1c883970b0e35fc69d827f0dee335c2ae835d17e109fe69d8391072e318c3838d0306b609fc7b1436d8396016c1c886f1072e11d4390856507d61d8c6bf8d8118c634ec3838d0306b609fc22283430f122d643d786dd06d91d8e378847503961bd490087630fb630cc6aa47db8dea1bc46198c671f8635023c6c2070a191d8e90084750396017c3be87630f1a35043828d068f1b1bc4355477d99f21c1469a476385b21d8c62a8fc319ed1d8e3828c5b034e0a0c356882d23f51c1e37a86f118651c1603188248def00f423a83608397348c342842b039618bc2ed92010dee1c1402d86f91c9e28a2382c6b31a4d1bde02f805b0dea19e437b86f9807a11d42ad46f78912393c7d1882f0f9a08e662c8fbd1a2d072e0e5805b04321bcc37a85f30022005c21582390de2393c484890b0d16203211cc4750141072e30681cb1a4e1acc69141cb8c1a17d4311805f00b6072c6be8d531b1218e4417882d0f9a3d9465d87791fd632dc66c8ca102da01b40ab8ff1204e15042238c6483971354215805f00b6160c3788587039615742b18561184a2d9c60e8c210e0a)) (q (ReplayFast.packedGroup 6 0x153c0e083a9075e24a20e0c709038223748fe88c68383102c20380ed0b5612e4259865309aa47320dfc71b037e0efc10541bf8e32007c00c81bf0de217bc2f485e1003e0064008801d07c618b479f8305038215841998331084240bc156901c837f06fc3c48409081a17142ae47898f12237427288cc8f131c242cb85d1102a3aa445488d118ee22ea3c3c71b0419126624c84e509f6226a3bec599074e47d23bdc597075247d23b1c5b123f91aa61e086a88ebb476427791d68e8b102420387451b7e113c3acc4571b6d1d1620484071d0610d4745464b87ce192a3a0cf4907e11cc626c85d08d2b074c34a47098b6616dc479470783a216ac76646f78b4e14fa367c025205d1aa60758ed28d2b1bc484046878446387222ec45d1cee36ca24bc40b080e19d424b449b89b6126a328c0ed1a01192e35082f88c8316ac07681e48c7b0edc85b462d860a0f8c1ae445d9b5a115c22e8e728c4f0ea48584607875e1d643c245d78f1e076a2e6c941113a249449a84f123a21eb22bec4fb1131155e1ea8f188a9f017c4524543879612aa27fc89111363d4c44a44999142139c4a744978b5603dc25c4491902e3ab43c242ad84520964156448d87c63cfa238c4f10ba111ae02f88e688cf119c4a386671235119e32e865f122111160af850e88870f6c7b843fda28e21d21acc9430cba2562084c5b7079e36ba02fc05f06b2042422c844d0812394a084c35902120ff446b443588ba34c21fec4070ba6205c3b38ead08d6110a1acc40706b2042472543598812101c724805f08a6115422584071b720b740a98de7097e233217ec3590e29042608488d6830f470439a410989aa0bf40c3810900be112c28542dd8032004404e4187919e169c16e83fc8213042417e805f089614240ae84d5030e0ff640b85d2830f101c3b38ead0e2a34b40bc865305ca233a084c4d50a0a04242d288cd118e16cc23591ba821314140ae82fd09aa017c1da85a5039a0ff444388cd119e231c2d9847b0ba2042440a88170ca6198c33386571e021f8c3b38ead115e1c5421c8eb9005a05a43668435116e061c81b875d116620843d98695219510d6204840706461584468842d1ce5104610a82170e590bf646684d500be235c2e988170ece1c547568eb90a5e2054867844b0b4a07640e685b30fc611ec17e84110116143a208c4d50ba6205c7568d2d0ca61d9c21c80bf116e231c81b8505115e022446e42fd9166169426a805f11ae174c40b87670e2a3ab475c852f102a07342d987e308f63a8c754844b1ea6149c46382fd0a1e0dfe38c88e285fb17bc2f485050d5222a468888e28213169424c8d2c80bf017c46b40c1821a1f7a02fc37f0b4a104423388c7088a0dfc46183fd0816101c40a88171032207c3cd8f010ece3ab417e875710921c5421c8eb91a5a05e405f805f0ca61f2c3e982e5096a12e444485010a0615ec2be8955113a252456b8655018216cc48b81090db21b3c495890f120a10d4087868f05c6052c14186be886b245c1da81cd124a1c948f68ec30f7224d41e289308213181439888211e661a1c084843509a5119e2228467102e11ae3b38ead0872125c696446786fe16942084445918611142b288ce888b119c1bf88c30b4a17a400c840b080e433c23585010a06111423885d1102e1d9c7568715087234b40bc80bf0ca612e42bd857d08ea22dc46e888d15ae22bc48788ad20c23682235c37f118616940e688d708e2174440a88170ece3ab438a84391d7234b429787e3091a231a233c8d706fe101c46185a508d6119c2388ef10ba111c62d885b30ac6252a235c5651185119e204837f080e3a0c6a58d4d0b4a07640e683fd0b5a3b342d785d1102a205c3b38ead0e2a10e475c8d2d005a17fc46380c50cae12343f181690d9a119c29787a30a36252444487ff086a1cca233c5431d11104620885d0886f05e438a437f91ae0dfc23384d51d5a34b42038767086e10e2233c8170b4a235c20885ce87ff0ffc2e7444787960fc2222c89f006a24ba221c4391a5a10de05f8653096a231a208c5b311990ffe2d985b112950eee463837f89b223321b6c36d127e13bc4a7436d89b213944a343599dc234b217ec7671d5a1c542988eb885bb101c2068767226a1c52112c0bf102100a671180290c0d051e323864b05f1027e7268da281130ecc32f85970dfd021636482d11729017e300844280b73cdc077874e80ab396c1438e3c809f00d44cc402580b6013c6e48389072e00942378cce804b347c027805b1b920e241cb8cbd0049012e1da87591a590096027860f1eda3164012804f2412012c3168d1a80a70764105404b9a46009468d804f2412017c3148ccb1a2633d402a88291a650096044805300ae013c90480850dea101c379860f1ef6012c309805f00b6393c0a3809f1b0e3eb46458557004a189a04fc09f028f012c02d8d7d1afe3eb43fc8c88813f015c02587f9108617e422340898dea013c20386f30c1e02147bd804b00b61d3c6328c6318ce332c25e80890cea3cdc2b290568113393c5ba408598b2014c02b80890d62012c02d805f0de2349c67a8fad18f200946918ccb1bc602143a086ad0f161aaa044cd2318b2012c02d805f00ae378c6558053010a00941b640538096016c0a3836c8097014c62c805b009e1d3c329839b07120b4c16e8d1b00b6) (ReplayFast.packedGroup 6 0x1826727802507120e6c287850b0d8e0b3c30481630952178450a4609804a0e5c1c48608805332cc012863b16c218fc5b28997105e139c7978d3918c200a46bb46179e2e00941cd858b0b060e442bd858704b60a5c30b82f90d33054c7f48fdb013a3bdc01f82090a7e07dc3e0461780221bcc37a821b04ba17cc12c825b1fea185c360859a8c2f1a14012829707121bc430888651dc61b1401f8025072e0e24198858b0b0615ec37885871fb612dc2f084230a7617bc77b8b8317162e145c08b890d32137c39546158c2e18546c6470786ba09b2017c03b005d1ace2ce919a8d031cf41b28eb68cfb00941cb8389066218045a4460986622d34300c0251a26339c1908d2e8bdf00942f78ce919e20c8c65445ef9ede0c841938cae8bc300946738c790572349a11cc06907360e4411c45cb804a339a12bcd7b04ad164631d8d7318c611546b1454f9a3e114c68d44ff8b4a38b2264cc9f193a114c64d43ff804a0e6c1c482cd1faa0ffa258cb0316d22d141b68b60893300ec7af43f789ce0fda24bc3c9074e1664238cc9503b911ae27d8f4c88cf004416982cf01623c7a228c01107be0a8c1828ec31e6a075c1c38da90042460c790440b87260e1419740e5802203748c940d98022039406c44098022183403e44078022014400143bb8022462c63d437f86d60fd21b6c5271d4a3d4a03dc3a3217d004646b801111820b7403d88e285bb0f2c2da81c18b2e07020d2c5990aaa3d2400c4135825a0f94785403787ca41e200ec3a915fd00661d384468023153c10382dd0022080c0d24011806e0b7400888d706fe006400e88910932226c09a8f8f112a1ebc1e991f085bb235c03d837f0022007400c854f040604d47c7803705b90d661ec904c85bb237447188a922aa22ca144c5b510150a1627d828187aa47da13ec3db1dcd055607582cc806f153c13e803711ae1c64008849704060d640aa88151d523a8c008837f0032007409a8f8f09fe0a044a889271ea623d2140c28111e635e449142818182149c477415582aa174213ec59711ad017e2da8470806f081c2a7401180be229438f8281006e235c00887070b5e135413e42818f1a00da13ec8af23e6237213cce251b4e0a1471f41c98ea209f413c8e32834b017c4474037806e1c7c46e415b8b2e467a01bc54f006e1ac42f785e10816101c33d919682a30ae472e40378bde17840a8867d006e119c72e41558f96226c278893e82a30dfc2f785e10d021b2201bc3bb11ad007e1ea8697021e20ea008c01f002206942f785e108120064203801d006e19ec2828501026a0b74101816308d500de00f8011034a15ec204840b080e12e40a88d2706da12242038d170812348c68d8601004a0dfc00c861919ce34ac01b86b3207e09dc144815b18b1007e0d28011003e17bc2f086811a4e05540e4847505b907260128e4f052e16420aac409080e055428381631276199c486401f8bde178434080250812101c2338d6519da354c6be8d3d1b120c843044011802217bc2f08681003e349c3dc81c90992325a0e4c37f1a550046008801f8812346a008cc97081610240d284d50af61bc446b8019080e072425c815d0022254448a85b50b2e172c40b8ead0112253c280893d1fb6058a008c02506fe1324677840b080e15ec0e484b9034a0e241cb801f0022254c140850f08ea35fc63383310aca0a240ce8bd28503101c1bf84c91aaa0064280828108a23f6c6334281912e043410188f0839310241bf81a507360e442f785e1080e19ec282850105f20b740b1893d112e043c48f41a58af61bc446b837f0812102c20381c90962194c0d28d751abe0a0464e84c912a224542da8597076644ba140c1c90502101c2bd840b0966006400e878e834b15ec203840b039212cc00c801d0fa60694140878f8f1e254a140c407081615ec0a784b2834b0dfc14081a48fa715ec203840b039212c432986f111ae254448a85b50b2e0ecc3e8c7370dfd1f2e26c84e7113107262f785e10d020dfc2048d270f72072468f47b9927e199c48a43ff87360ffa3d9c45308be36d20d2c37f0812359c0d28d5e8f5f1ebc44a810d11dd1ebe08e810f11211d1601282cc84fb38ac13e8e3e8b23240c33388f886ff235c1bf871f0b211c260968f8686ff23043d7837f0e121a143a288c68f5f1c241dd478f840604d23c5ce7d1cea113c73c437f86fe16423c4c685235d1d162ca91ae8e570f4443147098b22102c203854f0e121b048cb47098d8a1642382ced721c51a563b391c68bef053c00145e987920b7a2e6c3c707e516466eb807b11ad15f68e985d28843463440b43ff804a0b3a1b6c44b05ba058e0b1920286b316d42db88f4855b00941cd8389059d06fe33087e880f71c6c46081bf0a9e080400f8019037e0ab468886950b220db41ff88171d5a20643ab854f0b52159c03d81c50342112c37885c90e0e207c39e8849102a200c3cd86850e321024008840708421af435f83590afa143423b8f3d013515f62d885f707ea173428a872b0a9a1c142be83c7215a0b822bec65d124101ee37881bf0b921c1c1f487190812101c0ff8201020a1084286847700f6052c2068898884313bc2be440d875231c21b6c54f0e3206fc2b186f10b921c1c1b6801900221424461874504020272156c71911b907061d48f56837f06fc38d87870e32))) (q (q (ReplayFast.packedGroup 6 0x1f482f8aa280fb13942778a9a80b70a8c41c8ec300a20f6c760821d09163a74021807d076e3b5411a8b391e6a11941c8857b0d0a013c02d82070b2e03ec09e8a1105ce2b0209ec13d14262a941da85b723f904f643184ad07a2280207dc9f513ee276c3a589ec80b70a8c41c8ec300a20f6c760821d09163a74021807d076e3b5411a8b391e6a11941c8857b0d0a013c05f805b03b2143407d8a1115820f5c2cb886281f70fac07d8a09155e165c25640fb81f63bd453e8d8312f903ee07d89610b2e1d2a07dc13b1cba1974503407d87b60814101805a80ef0be403e82f2809f0a8c10e8e9d046a014441c83db1e6a0edc76a804f00ee03bc0ac815d02c604f423b85651bbd01de01a897880b73e3407d87ce809f0a8c10e8e9d046a014441c83db1e6a010c232857b1d82122c0f48ec3009e3cdc02d80f7006a275c4d889d9139e260c6e791ed10f9013e151821d1d3a014441c83db1e6a010c2328ec1091607a4761828705e61f3c13e806900ee08140274287829e419c7eb804e84fb0f6c15188391d863b0402881e9043a122c74e82351e6a010c232857b05e61f3c0348077009e081c04f8c2316420b9c572404f806a275c027827d050e143c31b8dbe843b014400282cb066907a602883db05460edc59c88391daa3cd443c8391161e1192028c71f10723b0c1518ecf07b601443e7821d1d96179481b83b7059a183476a8ec10466185c79a858b024e00140f44349a3da205a13ec03513ae0a1c27089ce843b0f6c1db82a31d9e0b34028823310723b0430b8ec30f9e049c76a90371e6a162c13e86470d8208720a5c14b0eb6174215bc98f09b22632143c035138101461db82a3059a08cc1ed8839206e2ce476a8f3500a21c1c32386c10b1604ac10ec3b7000a40dc15182cd0c1a07a633c8f79041101467c7806f04f900161518839076e0f6c002849f070e0e7a002c83907b60a8c1db81e1000a3a74195839f03a601440778208827b01c403b82f280a30f6c15180051d3a0edc41c832b073e0144811822903ae087422880411e6a078483f81e902ba0bcc0cc8ff70dd6159409e82b7143d001600283db0546010441c8f3508ca1b0438d8ee284f309e441e8287069120f66cd883b85163872002c3db1072194c00282a3076e2ce476a80411e6a119416586470af604cc22181c90522162c1ed89f91ad628aa41cc3b7072e20c6012833090530be45c3858a81f7004c00580fa904b2d3c0f8480f851a44e2406c5a3019638b23fcc59d0f691fa61e48c8f1e81138e2dc84e30fcb10b426947dd83ce3aea3edc59507921f5e333878e8fa73aac7a947cb81823c3c1fb47c98b6218ea3e0c01b002a00423dcc5990aa91ebe2db8f408f1f0ea485583f28f1b16d43a8c5930e6e1e12383c2a305e63b4c20482cc8baf0e9c2eb8018868b194c01742c99d523d4a162c2c505920e7a1a0c345068238da1a1ce190686382a2f3c45309fa3dd476443ff8bca0c142f385db07fd1be63a7906909691bd619a874f05c91a660388f268cfb12d43a68e228cd70ea48c8463b8b26173a25dc715097610e22a6c5150b621532008c01123310cde00883368c2f0044825461580223e2a304c011230118060088cda8be7004462445e3802231ea2cdc0111225162e00885e28af70044675454f802237aa29bc011123114ce00890d688cb004423244c9802214da028c01100a101f6008807c84c7004413144b1802243221ffc011134d0e4600888548713004488c427f802219aa12bc0111e19058e00890ba82b700447c2413380223dea042c0110be500860088020805300a467a80291a460e5c1c8835b1a66344c012829104fe0d0c33e402f8b2e16d43e84029826600940178297005202140ad86f11c9e07dc25841339a46009401782970052021467d862b02b6393c78b8162810b009401782971c9e056c014858307221bc41cb870700de07fc258402f80d2056c0148d231e2e162c2c183910af60e5c2c380850e0e09dc0998fdb04ae00bc0af8ef7013a0824006908684af00946738d2b1a36347c66385fd00c2210a099c0290a9d02162a78f17010a09dc0b1815303ee04ca0b1c02519ce34ac68d8c970bfa35747d1408580d209c41b08e11007241141cd8389004a0b342c5857b0966020c2f0808519963e420adc025072e0e24198816300d200a478b86f50736162c2c1857b0b0e0ffc38f8fdb0d320b342228257099200fc0ad809d0bde081429985e10c1619ea299cb7d170a047458343ff82c6348c29983fe8a9f1bd437886f88a6701a42c585830af6161c7ed802f02be3bdc10741638052348c78b802507121bc41cb8e4f052e3dcc0b183310a6618045aa8b4b05ba2d42299c025072e0e2419885830b0e1c7c299815b0bdd14ce3788b4316a62d545a883d50b2e47da1ffcf170a9d08e628a859d0a6500a600886171e2e009437a86f307220e5c0148f7b1eaa0ffc11c835d0b36384443343ff8d0a00941cb83890662348c3788e4f0c022d345aa8b510c763dcc0b185b50b2e173c36283ff10c6205c5a98b3f1d5a1f220adc53b1e76159c0b6855c8053185c012839707120cc478b839b0b16160c1c8857b0de2161c17c810500de1a647278029025a18040ad40299a46161c2bd85830b163c5c1cd839105f201bc34c8e4f0c2a185c304802882b72d54580815b16a1) (ReplayFast.packedGroup 6 0x261e02c8983822223563b38ead11a9256e1e984e5023a47c24a9c80111c33be439848dba0aa45a246ac37b076a169438a81dd18e20594016904286970f5c0e78ea91d460d2c3d848cb876e229e18285eb080920fe1bd85c307ae0e8c1f987bd1d461c3c386861d1d521f7c1a1885906e61dec36c86db107d223e1b98768907f130441f45718b460f5c4478571234510163b8894503420d62201c3a903350dee1bd840288031d9440a886b0872449c2e8437b880a0dec46a85991a221c6434288db0802232a202c405114d233e62b8084880b0dec46a859912a5100e470837b11aa16642028403039a16d47d3451d9a2214742e4895b042122fe1e080eb03c90dee1bd88d49147171c1c481fe86f70dec451440189ca10022b9c65f119d0dee2b9837a88033a543f6840091170ea47a6437b930623844538203040222fc44588cb0752165c20284030b660fdc40a87e306f611ac4c349838b2e101420181cf0b6e1f8c3de866b1305261e38c88da930716dc2cb81cf080610143f188151306222c47c88ca9307081c45f45738b6a165c20284031306261c4458201040e229c45f81cf0ae5261e27388ca930716d42cb84050806174440a881f0fc61cf40e788a704061da445f495b8aba157c8334959878a1d024aac3e92289100620084030b66132a4a9c4050806073c2db8fa692a314940d981892021049609481250041253e87184c10fbd252e241808492930c141a34947875244a24a1c65d1a5915ce2b989418e7a1da249fc7711ea524f60f0916f033924ee08783c709ce16cc2b48f4d07ee0dd48698814926b162c0ff493192422922497c1d91de9010e151838306160b3c7698043004114f66228afb219e2fa224ec49d0a7a3cea495c9210ad6007a494c3df21e122ce1da91cc8bf317e44594927808243840cc492585e202c468e492386f20ad4238492187aa139c48fc69710c5246e33a8eee8f77165402f4799874a46d2389c29b0e261e643dd4919855202f21b9c7c50fd61ef475183cb0b6a165c1b988588eff04b417b46df8dd2150a193d09d09d23b6a113c3270efe089a2adc28d0ab516362fc86de843308642c648cd843223321ffc21907fd114610c845088cf086423340d984320362072c21901c90eee10c83ba866f086419b4917843246ca300c2190c0117ce10c85f28bc708642f1459b8432166a2c5c2190b1514ce10c85328993086426444b1843212c21c8c21907210e2610c838884ff086413f42578432095a0b1c21902c5021610c80848043086401048ab841e0efc63e421b8ca63fb210cc21b115608640e448aba19a22aa48ac3a32369244e1ea8eb48fa71f4c3d6490d8cbe2432488c5b309ca3d32487c4e50d1e04742b4917c921b13942cb8eae92170dac385490981a6343c39a49078cce16843c749058766200433390889207139c7a648fd8cbe3aba432c3d50b2e219247dc4f1236923e62cb83f691eb13ec8f948f38b2e23c6783878491df08cc30b48eb9926194c8e6458d826204bc01085f30b19239e14a8357807a0a421aac35706aa0e7a471c16500b21c8a091c0590152048a46ec30b21cd235e186835c884b109421388d1894a127429a858e8f03003c00581c48ef31de47e287808ab700f42ad48cf876645fc37f48cd83aa058c1c348c7879616d488948c38b6616c45b848c19b9212d202ac0551c4522ee1d48c8e82a305446e548b78a0a4782459c28b20b10d461d18350915f0f8c6ca486789ce219a162c025058922b60e988fa886b116421a48a987163c7209ec3e702791f0600787c08a6f0f6479f431b871a14da15cc66f19990ac61d5831a849b0ae4158421384260932264c87909910d461b28350914b0eb475f48a1877e2caa44fc38b1e7122761d191108f770ecc3dd489b87663f0229bc39b0a6d226637d87bc912f0a8c7e34569878e15a42b584d120ee1fcc1ba8c808e831d042e742c98592205244ac0ef212122461f3839e82ab0f040aa4839907244a2447c5a31c5922362d98f4c8efb0e9c1e485b70efa0fcc0a188ea911316d488247f58b6a1fd2443c3a723b921b6273907a90cf043c8d2486589f647da42cc5970f1d1aee35d90e28bb31b6c36c85d890ab0ed41b483f090a30f848a8483d8e7a006241cc7bd1d523a8c05b475b86ca191e1d48cc50df917de2cb90de816f1f7c05b90e2891716cc2e7446589aa0582210c5970b9d0d362da870e8687165c499434188420d041a18e0c86830d341a08e2a8843391c1a08e18872b1a5c08e90dc86e71c3c35a85d0859704b417942879c02381c1908dec84fb149c74b886c843b0d941fa41e98b4a189a0ebc5b70b861704620415d89b6424a09ec6a10e2d016e02889c309ca26fa028c4f709ea137c4e8404f83aa075c01085f7223500161db8005009e0e54199404f90720f6c79a82a3076e3b5459c8ec300a202fc027821d1d3a08d402184650d0a15ec1c8805b01de03dc071861501f604f40ae81e915fa261c5638ae11b062bba0f4c15d0b2e1cac2568ac282bb16640ae85b510c617441b9842082bb16641a485d10b6e264c1fb8b2e827b0f6c15186850b160bcc03981ff0b5e04f42cc83490ba104f62cb89e50e5627da07dc0fb09f613944b940fb92f6139c556405b90720f6c1db8ed50546087474e82351672014479a804308ca0e44027805b00fb)) (q (ReplayFast.packedGroup 6 0x16ac0e8855d0b0a2c7c192c4b3064a12da3dbc20d00be1edc2e38b8b03c202fc1e08563151e2e040829102926313ec27384f118591ede106805f0f6e158c54785d30b2e0f043908307216e24c45c28a8c926325044984b8183fe2da61c583328f6f1584106805f1716165c4a885c7031e24d42b18729170607ec547850b031e2ef41c9815b0f6e01c4032806f0eb2367c5b48bef17012e0e2b1805f171608342e38f8712a2063c49a81e703b22e0c2cb893117df2a3c5f0c9410ba52ef61e081d117792f260ad8bbd859a2ece0129152846b0e3411a82cc971708345be81f700be25441e08bb3041a158c5be81f703723fa45c547599b7e10d43ac8e82976707942bc915d07112e0e5c28ef4871306e41c4815b01792df606f8b8280bf076410681e700be15845e48ef51ef203dc5be83e5176605bc5de4b7d96ce3e1c5be4bd994fa0d945364bd78f0a2ad25becb7d14d92f4e27384f1185d2ef615183c103a22ef25e4c05f0ac223c249ac3e5126923c647885b3155d2efe3e287eb07ee2aba5dec745073d2ece1518f79078224f202fcbb300be3de42b0820d176a2d9c44b872096cf27648b18b66976b171c0ff838d1f8e1c825d9c56100be3de410681b3033a2ec60238bac963f2c7c2874bad963e1c825d5c1b903ee0e245d4c15b1f692e2e28581ec80bf15842cb805e970703c41c4405f841a150402f83e505462e0c0dd81b90f062e2c5d2c8fb0f9d2e2e0d983c10712067406f81e50af202f25c1c54100be08341f285c703fe2ea400780f1123b0a8c1e0893d03ca15dc5d348fb85462e2a02fcba5103e1cf440b8ead102a3a8c2da805f17060f2c71888fb0e1e187419d83a90dfe17dc3d685ff0c8a1b2c48e86ee975308340fd858b0a4a171c5d3c55d0ac62e525d2c7bb07ee2a6a5cacf1720ce3b9a5bac9d916cf3f4c0ce405f80be2d9c4758785180123ee47d8b748a47148c36a4b8b878244ea0d7c0df035d23c62cb8aa514da2ad427888f0800f3a8c3018ea91d2217dc8b589470d9617fc409800680bf165c5d48bb700be2ed25c3c4f115352e168e58597155e16cc273888a96fb296455a917114f92dd65be8a609283250440f48fb8b2e2e1447d8b7514e12e0e2cb8b82970b23ec5df88eb184d2e0e47d8a9b1242293247dc3a311f52e065fe8921176524c64988a8296fb0ea447d405f8f0a3be402f4b7586ca1b7432348f389ca23ca0cfc4eb033d2dc6350880496cf2f5c5d48b0117b12d9634b8eb10a4d276600a800b03391376410882c818304342e080c10d1613723b0c9d905e511c61d38470835f03c40104009835e1d840044b638422078c2f94b61858a0cc25acc229060a2d6463e4b5d87462b0a5acc40b1f3a452c152818900411a061d18680862317b41884b57875237048944b558ca62d4e7f3916a907b205c40f8dc110792d4618c8efd0f752d3e1d681dc969b194c8274b4b8fd60fda471c5b711c51e463c887fe8e5f1cbc3ff4b498ece3a825a2c76f1ea5238e2d98b288e7f16dc39f87ae90831f4c554469b8d3621043fd46f38de63d1a403c2291d391bbe37788070ff90dee1bd88e282470dec09145d986f6176225dc37b09752d0e1bd8f3284270dec109400986f60022399c37b0e651c8e1bd8722800f0dec00347fb86f61fea3ffc37b0ffd1ff61bd87fc90430dec410472f86f61cba393c37b0e4d071e1bd81c6967f0a942f94b3388f212da588c3e503a619d41de82a310f240dc59c82ad01ea0e4479a882892ef194c852434986922ada158cead22d60ac47b4475f87520f1c1f687bf23aa197c14d875f056315b41584349869225dc5888597150e0ea45998ab91552139c38c91b515752cce1d484fb1666294c55485b3131a47f48e68a3d153e2cd63298c86966724ec5544b2b8616162a183c2a307820f940e988791672376c1c882f91052062479a83070b0e4612592c413077e0c1485b80b30f821804590c58b03c52c7e07b909092771a3c49d4b118692083a586c817103e37046b8434986922ada581c30121292c065d287f10a4d208e2d98aa886932c04411834912ed24361d9890c86932c0c554910911f20d2451e4b018e362c02585c479017e456a583c8f9021e20543cd82e2960325dc5298b0115752c0e10189f09603165c580492b875e47f2475c4e71255208e475820c8efb0dec1d983d70b2e17444318815102e3aa47518ead0182180c8e486ff0d9618742ff86591045125e3be849695fb385440b4afb860a17aa475c8eb0e362aea475c97711d62ccc38f8c47027630e2475cafd041225dc57d8b0305460f6c4758711102a2c1a475c2a30b6a2cd458384fb102e3ab447583af000a2c42475cc7111d62c92581c59716062c1c40a8ea91af203045e24b078b2e16d447c85d109f630ea581cb0d050a2cd257dcafd041225dc57d82a307b6225c5068711102a1eec47c8c28960324845544afd956e1c7c2da8977147a23d455c4afb92ee283452990a3102a23e45544aef86b246fc29b4ae18962010a563c5c10d1e04747a98f1b02b90b0686a866101a61cd41bc8d0b05812b0e1e58e99101527660b9899893af0f2c1d289cf9d32149a4a9c59712a527062cb802f04363c621b9c3730f5926c61e38f4c934f05cc22188a9133301cc0e2499789b21a5c8d74993876a46d24c7c4e50d1646ba4c6c4e523e5) (q (ReplayFast.packedGroup 6 0x165c2b1871f0e360f7405a850f00a2008c05189cd151e24846cf827910e224046e485528047005c38d871f0ac2158c06080b500a2143c1dc8023026e458c136802102b602740588ecf05aa0a542f68f170eb104de1ee85c703fe3d7c4e6402384ee005c38f8563018202d4028850f07720fac157800b00463e7c07a822b163e27344e285231c463c5c01f8613044e20242fe8f2f105e18fc3c583711be902e647b89f4816b005c1ee81d30ac600a406085610b2e1c7c38d85110eba16b435580b51f3e3e3421181f70172028c4908a931b3e09e47c88871213502e67cf89c704da04dc04e80b90aa2154e3ac85ec84db01bc0328294816b005c38f871b0d56158406085ad0ac61d7428883dd0b8e074c0148f8703fe154c0dc80b5001a2cb424380a304da192450c40b58b8e07fc0dc809d114602d40f64b2d801a08ac24385e51e292c7e1158290962f009414b4921942e28ac4908a229433367c7c88a1895272a8c5608b5113e920ae754881510552a3e0fb820894332b3c5b78b5116f5275615188570e0e3ed411590f70041274e1ed82a307723bbc16281470cf1148e16882cd046a0e4c29141d583aa3aca4e6c1ed01ea038c4e5c20907f2228a4e3c22910b63b3a478c065208d030600b871f01811836085810f141117b652f8a990f1a2a4a15cca19144a1e34515416f87b60ee47c7844302de17b47718e55026505be1ed82a30f9e3e3c00a83108183005c38d816f000a315c35580c1040603dc7bc8413057204e40c4849f00e23fbc04285630a1e07b421f80690c5d0306286816f002e001438d86ab04060302162c2d30c1a0b320b7c1d1002e0ee447880f71ef20fe44e382a31dde0b34162816f0ac224f24e3c8f1002e080c7bc80f70ac204e44ec89c58ac63fa428781ec937b1bcc11a48f1938a26f42b088f0837b09940de835e91e324c400b871b0b2e23c42568a130b6a271a2c3c5870da60e7a4e3ca11140e24ac4ff49c5802e26f438d850d0d56030609c80c11262271c4e28de91cbe1a3459749c7821637724e2cb2d11d62cf2060ca5714b227f452780c1149926f61018016911b10ac44649b59dfa0c624d7c11d128126b62778280935747a444142c985923a524d4c3a9033d26960de81b500e1268e4e684d913a526461e583c5162d26261e28a4691c30f2c1e38bca8feb13ec3fa48919d2e1eb2446c5b308f6136426647298ac200ca312c41b01ea12d2298c3a911190146273805109f6305a263c817103e1cf45ab4499935227548678984887b26844e282811385005e00b820e86af0e9c4d8432b846e1842038c07101c60082019c03312e90b5641a90b305a906760ce84e509b2272a0cec9d109de271a078c6f10546224200bc56101e21c6400b40f1841a067400b85310ac6016c287891d0ba62054780832b01ee03c482e84c70eb225ba195c5c5123a15742c285770a1e016c68886850422041437883c103a2150447083250e5210f47f48759138626fc4de85b302b9067600b8719041a005c29883c103a20fa40d98b7d0372158c02d850f065606740c78bc8833b12640dc81bb03660fa42a0819d03ee262413a86248657005c2b181b903762df40d985310a820cac2bc87830712016c28783e9131209d43128357014526261518ba48a631584298432b87820cac0f249418b6e45ea470c5c503ca15dc106891d0ab914c61068563002e1c6428788e1037607dc4a084c7014600f447d82750521089e7478e8d1c063a1c29886050d96089a4a0cb7d03d923862b1801711c2083448ecd1120ce0842470c01711c203dc07885630a162a3c10685630a82344410884c7124a1892470c5c50aba14942c285770ac61bc41e081d10a82079410683e91a22084438c850f064a24c421e8fe911c224745b348e18a8225247fa8624887b2f1c0378624887706f40da8020835f3d54692405f8982174200bc01712fa017c106419f879620547f1881e80bf158402f819f002e165c1d483cb0b6a0f0401787410ca610ec21e8f8703760d1c1af806f07260c2c0d782d2887b26bc3c689a288770d944b4405f802e067c2da805f0b2e26d42b189b309d6174440b8ead0ac210ea0cfc01712fa083400b8949033e165c2aa881f0e7a205c75683cb075245ac1f88653089210f20cfc5b50ac6017c2b08017137226cc4da819f102a3a8c4db85270e420c1c4cf47b7935626bc4d189ad11c21e1233bc9910f0a2622337d03512e110f64b5836912c510ee4dc878513490cae5be820c80bf017c10642358cee19bc04240719752008202fc0f700be3de45da816d17622eaa02fcf7900be1c8444b856116cd017e10685c703f601c47bc818908260f040e8805e80e308342e381f703f60cac5d6405f80e210ec0ad8b38802f08342e387b701ee017c4a88413175631cc7bc85ab0782315c4a081ff071a08d47da8601163e10f421f8427002e19bc25cc48309712c7e3db805f01ee250410685c712a2104c5d581ff071a0f0463982cd0ac620d42ae904f0cea1c824a0c05f0f6e315c10689510b8e07ec4a0843b88263de407b85ab07820744038860102b612145d982d50cea19dc3378085087600a428783249283083402f89510f6e104c0fd85c701ee2eac4a0832b98e63de407b81d106560b142ae856320a125062b18029041a171c3db80f700be25442098bab1ef2) (ReplayFast.packedGroup 6 0x270c1ab80131459270e00b8357072e270c87489c30026165439f89cb040627ea4e5c9df1cde29024e1c9c3138b061c7a885b712c2080c4af49c3802625924e0ca39030e27b24dfc80114710e5e38f801686af005c1cb8357137d17f62fe8a5686af005c1cb871f040e16542db85d1102e3ab41ab49bf840a27f21cbc0170e36165438f8397137e0a048ed43978b2a079c2db85d1102a3aa41cb8980937f081450949af900227ea4d6cea3134b149c50449a38c5633ea17ac19505e91ffe1c987fe9343024c0b049979286277a4c9c801148121462758850872f0f544318697072d26464f68735147126365219109155d26065578a591ea6284a498c5b30e61248627784f112f524761e08b58901316544cb47318b2a1cc202dc4d910110146028805a8ab3156448e491f92620672196c32d176523c62d9898c91bb0e4c47648718792264242cc0130691072e03281ca90ab0a8c25043ff87be0ffa412c3c910490e3e1e28854809f0e3c027482987ca20a2228c3bd08a1188e22986228a9311342a44621878a29ea00bc621002e13ac2b1885189b22a4240dc59707521d02310c621002e2a6c40d8783149a2a941d489ce90371c6403e47ff817a00823dbcbd313451e8e54d84e712e11e0e1e383cb17851b4e1d489c08c9320045194621802e0dc654084d91505005e00b85410c4219241b885970da51ca632e916a8da729644fe83cb0b6a46bc8be85d1102a205c40f8ea91d5a1cf40f88059000d1a4e75c86cb0d2310e469680d1018a195c331872e85730ae406c467786da2a6a324c0170c420dc43bd8a07142618fe2ca8997141118861b8877b002e281c00b89fd06e2005c38c83c7142217c632e88588b0f16cc5044557951624ac52e453190022e3206ac74901a90dc6524801706e114762d985b716310dc65408a83140616541a3c3d3135d0cbe7a888010cce15bc839416995023d445194017802e293400b8371078e2a6c2cb8530802f005c0b48a2d061a293a0b4c01706e20f1c0b48a390cce21620b4c5950b661cc4073c621103d005e1b88017065e15041a3859513c222c45278a59039a16cc23d91af23721cc43488693102a205c3f187671d5a1b44749916b21be05a4331852f01cd100e1de8138868f165420183c70b2a14c2197c3470e3234441978aac868f16542d98731102e3ab438c834706af27844a18a56868f16541ab834689330f1c16f443d945a1cd44f0440393da264c5574397955a0a0455740e78f461ffa06dc3e901ce036c0a788a286e32a041b88a830b663d4451980178402005a1b8ca830b662a042ca8a4913ce0ed48fe8a8b0e322a341ea891e868f1c6468889f5065f1a1420143118f322aba186c5b31ea109b61489033052905be151830c8027005c38f80128183171431f9018804706ec28e40138ac2005c0098005002e004c1ed82a300461c6c2cb897d12e603041888e9512f50306011801712e61c6c4be801307b603041a381bb11ae080c3c183970c92126401980a509ca1a2c702850d046a09b477740c18b8e074c01180170e3625f400983db05460ee42c38203006605bc06086d282df12642da8597033a05bc2e8872b102e1a2c3b3871513010c4640a88170e223ab433b41399d5a04e212fc851037621c47c3415b807a056a116d1430b59089e114889302b60a44034801101be271a0b7c5970f6d004e00b871f0025056e01d840b1ba904e684c8b48826f16544d640138ac2158c00b802300261c6c2cb89630146016c287843d016a3c5c113406f8d1a155a009c5630026237400b813707720f6409c81f7068e0d7c46b8393061601bc130913302b504de09b88f1002504de00b83f900260ee414a806f1e0617c414b8893045604dc0b785c7027105be40d855c8027158c46e80171342004c7c3825f02de0274104803b1ef105be1ec83710621004e4d088dd002e008c1dc8013051a01a404e91330076016c28783931ef20cbc3948df48027268446e8297045a08ac00b83f91e06008c02d850f002601c400d89210eb2158421340138a1e008c02d8013114624842b0816e9343005c46e829505222c7c114809d0026272c7bc856113b1262e4b0896712f6256c4b94921938626844df895b1315237600b80230e36165c0ce897b12fa0a044b348098b66424a203c3d90de50c36132830d080e0e7a3c5c2a322660a8c772825b0bc643dc038426d81ea0f6c15183b90be209b41048b2b073d1e0e133835e8ebb08d464946d387b60a8c1dc8f8f04da07fc0dc89d50f9d19267c381bb0c7f0bc41af430d861a099c570461384ca110a2fec68b149d17b62ba8fbe8b5b3f9481383348aa7171480c45239f5640c480d4511945627745a88a2082b708d40ad44678452102c767442391d62822188c9a506210dc6115829686230d7c1ae830b04be01c216ac9fd021a293a136c0f504d90ae60da88dc84db038c07b89ca82b7056c23341378a4a056c2c340c18f062e9a00dc01b001e458c45140b5a33a38f2011c0c1002e1c6c38f85610ac6008c00283db041217c405a80a30a1e014409b8b95057217b4113c27902df20d43ac41379f0e05ba05ac3db0546158c1dc80b5204602747ed822b10ad02d61dc856300520f6c15185f1073e00141048f3d0da6171c38f871b052a3c5c2ae8a8f03660c447c740238182082406080170ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7a1ffc007037e2a042cb837114e20ea42da80170ac22a741ff89eb04021aa45aa8a0687ff005c1518007037e2a048f590cf071e29845108c571f2a201c12e84b086e3001c0df8a8106e20e763d18be086e3001c2cb81bf15020dc41bbcaa3131e2a6a1b8c007037e2a04462801705b20dc451b839d13d608040da8377140d0e7600381bf15020f2c2da91eb05bd0dde41f8a6086e3005c00389d513d6158454e90cf14c20cbe299839d08a10c661e583c517e90c4627a85d2861b165c8ea41b587be07441df83ff060a315c81e81bd1caa02140da83331272008419882a9065906fe38f8007154606fc0098a3705df23c454d41bf8e3e01f41038007037e28dc1028a070b6e1c7c8f98aa2837f001c2cb89eb002e081450385b70e3e0ee403e8afd0ba102e651b8971220e27aa003c0b91386001a0b4c71d12d5001e003830d000e02e41978972800f02e40b48013000e16545208a391d2a16cc40b8ead05de080c3948a3282d31c6418c859502d206fc1d283110b661e644468a7c837f05a418c80b9002628c452183c50ac6142c36941698172004c0df837102d106fe00380b9002606fc1018990837f28cc51c8203037d0c6605c80070b2a005c7c38b71020a0c641bb83110b661cc440c87570f3233444be43778376004c1f2859512ca290c51c87bb0b6a11ec40a8f010b8e144c3f1837723690c660038f87020a005c5b880b900260c644b68a8d14661eec06691008633001c00b8b710172004c10188890b663d440dfc5b30e62205c3b389650632277a05cc0b909b21354003801707ca04b48a781b9036608047c3885113820a8c0b180b70f9d02e659580070402081405c81bf0b661cc440b87671d5a0bbc06a41bf950628e455682c113d902e600b800707ca04b47c382050402453c0d081b303722cac0df85950546036c3e782f321063b3c122855715c216cc39888171d5a2c7c0b0880f0e5202e258fc5630a112b86539889d14c5155e00b82a3000e0f940968f87040a08048a781a1036606e459581bf01b61f3c7678a830b66155a0dfc59515c22c7c44485b30e62205c3b380d5131e27dc0df8a429657001c00b83e5025a453c0dc81b3040208147c38719034216545708b1f1656264618688898b2a2abc4448990965716544ef8a31148628e40e683a7078a1cac2da91b90e621a1440b881f05f21cf414c8447067e1cb258fc2a31e16058c3e782f30d0a3b3c12291af14da227453e4ae18b2a2a3453789e715060dc439587310d0a205c78587670e6a28ca446c3c51e99171e2e381ff0aba04144464997845e0a5a1b8c5b30b6a301a05bc09902c1001e00380b714220dc45018a090b6624861d491fc816f02dc5b88016816f001c1b88a13140602dc5f043718e36001c50985b506e2004c4b08a9313f50dc600b8007016e284c2da85950ba23d4440b89fb040e0ee470a89da816f13645044007816e083438d8006816f02dc1b8807d124216542db85d1102e3ab40b487291325248600b8007016e0dc440286a30cf2082a1b8c07d0b6e24842ca85d1102e3ab41b84921802e01f410380050b2a16dc2e88817077238544fa892b13c502de00b8b71000f02dc10680b7000d1a4e37d8a3081ab290439a89f4816f02dc2db859501aa004c49085d10d26205c560897d14861f9c33080cd15c11a4e05b80d50026005c2db85950ba2205440b850d1d5a3a8c33f89932182197437d8e7f102629ca06ac5b701aa2b043a388171d5a081c4a189f681ab01f406a8815002e205c75683db0e220a8c2db83719326081c177cf51132d03562db859500fa174205bc71f041a1c7c003c017000e2a3405b84d9155d02de2db85950ba23d4440b881f14863ab439e916b0ca61aa44fb8b57237a29b2003c00709b202dc51c8801076621ac1b880d51fce29ca05bc017000e13542ca82a3041603ac35481550ca602dc435916b06e102de7548ea30e2202dc17781610ac6156a06ac6fb002d001e1eb80170b6e16542a085d110c6250440a8817103e3aa4756873d128a016437d80d5000e05a206ac5410b2a16dc2e883d710c6129c4a088151d52251402c869303b2207c39e88171d5a1f9c15786a90ca6001c02c813f117a29bc0d180d515051a4e40a8ea9128a205c75687670c3a165458f89e7117a29bc0d18692963f207c39e88171d5a001c40a4b199a322052570ccd5155d2a4e2788f50951f1a7c7ae4a1987be3e0233cc3c101d63b4c4ec867884d309a417b49d987820a8c07582c482ab0a8c0aa49d587be07441e082a301d63b4c16286f309620e4482441918322062c093812b004103562ca81130fb242a4018872301a9273e12c89cd81320a524e2c02502dd16a643588008a5b0f7c0e883c1054603ac35486f3058a01da15cc52d065a055212bc3df0b523aa47518711016e0e14154826504ae0ae40f2471d878a0b7a200c3b50b2a10021abc68f1219005e1ab8a4d0b2e005a1fec4fb07fa022200bc71d00260d5c00b87a3153625c451b873f10ce271238ec357149a165c38e8357002e27341028a06939b0f4c03e89cc938b281c10189ea8e3b0d5c52689c5002e0d5c38e8aa4939b250408e8a9a938b005c10283571389272e34b84df10c5271633b8a06938713c4337439789b2293a1abc39700fa270c1ab832f819a1654197435793860d5c4e280169387) (ReplayFast.packedGroup 6 0x29aa3f2c50501de19d446088948faf29e455f86e9156d1ed61d583d304991e9612c83df22ee43cc1ad8127025605cc010809305290ca67bf9052835b0c041d587bf035a1e9419447a18b4a1144025902d1c5906b63de87bf0f623ab40d647798a0a3ea23bbcfcd0bb63ba23b7c3c90f5a1ef43df8ea903e6261c0f8431587920af62d291d4849b0a6c32f82bd062a0934832472f8226016446a431790fa3a8c46d42bda1b20c5c59882bc8e0312d47a2841912950dd6584837516251b3604a808f004118160b68f7c8b47391471c8e0d1be238ec3bc8e468b43323c7a944db824e4452158c0e505610d461a8808489370264281816088e304b48bb437584462c121b1c4e10fc90ac625a84b708361214010400982fa002214fc39f05d60d8a125cfe106c509261c9830900ed07d61d48365056223fa0b5c5a308e1057634784db08f619742d081cf0b820f4c0ae90770fde1fcc1ba829d053e1f9c75687b50eee1e8424d90a90e0207d417180310c0a1b340b5824904961cba393c3e31e7e41344d1871681031c9c040475b876a0c040bd86d906461b6c396834f053e084a306c76f18ed085e10a82170f610b5630682d48e27276c0d589e48e170ed41d989de8d330ebc1da89e28ae316e487a45458d1a1c12266ca470dd2294a220ca730dd22aa21a8c3df04b24482197c9dd06d6278a18fc31f06d23caa18fca1b06d6296a15fc2bf15190a8618f8a8c83df3e548058892818b07bc22040ad818a1c7c55080c5151213341978a790a8a1c641518abf015a283c0e983e5054229a443c83bd006a2ce44bc839102690a862d0821d0eb61b743de8ab11d4616242b08ab6815b0ea42d082af11a63f9c8b590df0ca6195c0568a69006a40dc4bc80bf01d615c44f940ad87520b641b2821d10721ef41228ea906960d443ef80ad0dce0a842ec4545865e29e45448aa1147e1a643858a69006a25e40c385448e17200475e821c865f13345448aa1018a1c6455f832f0796074c79e8a270e16010c2998aab13e629a41d485bf06d630ac4068685026a25e2385c719157e0f2c51f870b14d200d44bc820121aa27ca385cf3d144e0e9438c8abf07960dac111870b07da27cc3df82010f2a455c4bc432f818a133438c8abf07be2a24507869905460cbc1d48a69223e1c4451387bd06d644a234cca0f15122a8451f83c9120d13365448aa1018a295426687d714f21c4c51f8719157e1a6453483bd006a25e410087fd13e51a6634c821c8e27199c48489f315561c4c10089788faf2a243eb8a3f10220bbc53448118e322afc408897916022aaa408ca890e322afc1e3820113e6221476f47d78b421f5a266ca0f14aa1c642668abe8ffb2aac398c5270e3b04e443e4699a0de1ef22a2c20113e513361b68aaa87f30d944f2431f94920afe1b68a8283df1a6406840d393ce2a140c28a5c81a318a478b82f6819b1a3c3468aae818b1c7455e8aa10cba031433f8a3f030e20044f988730f2e081c4bc8035019a29a46e682bf1c82078418f8df6818b2a8455e871d018a03444bc803514d2434443580d3157e080c1fc8a0f22aa2954151871081a71c6c38e40d1818a081c38e40c593e61c7455e8aa11cde25e41028a0f01a61c745508abd1cde25e41028a0f128621d43b5871510d63c04754865d1022034406280bf039a168446989d3000a2aac0828a6908f6136c2e081ef099a05ec3f181f300c215141e7800881a729545638aaa8197034c06680cb13bd034e4af80d312c91c763988a8907522af4550871d10ee1cf43d68a551556136c3fe89790cd6283c100812d13e6061c51f90c30d0a066a3fec71d10d63aa455e83a920e2423c68a8a0e8977059425d47d7878e1f5a3ddc1d1078203c23d1c7d315591cc655f8abd15121cc4550474586d6251a398c65d0b420f2c3c7471d957a103454446a18b2e45aa348c43108661cba325cd11091a18ac18281d307c61bc48f3463b879616d47ab45c7865a15ee15480208aaf04142964517840e0d22021c3e10782074c151804285df0ef40e983e1060a42dc5bf833105de0cb2289c6f1123a18b424689a31a21142e27791f4827b172409e43ff87d21d84108439d87d2074c37882a31e6a04b4761821113320bca19fc33f09950dde3508134868f1bc41f38f3505460ef432590a7024e23340b1827b0c2908ce26c8346835f08a437883bd18fa0a941f182330be634440d7821086e30ef4151874511590cfe21984310a2e1a42181c3030ff90bbe59f887a82df23ec10c88548087010c379867309620e4489f404385460f841e081d11da60b3c15680df02de0e7c1798131008508ae16982d107260a9411585f306b906fe59c8390802f16c42d98c3c800f001c00b8013146e0dc41778aa2802f165c19f837100fa001c0df8a81002e0ddc4f581d10402281c2db83c922fa1744082881f0e7a0b7c51b89d90a5a430c538857b043a29821bbc37100fa001c0df8a81002e0e9c8fa8a07025a3e1c53883c51e9a16cc54d4371802e2dc419fc007154a001c0df8a81073a001c0df8a810b2e0ddc00381bf15020dc453883a90b6a158454e833f13d60804503819f0c750cfe00383ff146e005c1b88a71037e2a041d48597079616d40e691eb1356114428580191c621c3c503833f0d0a36c401b450b879611441d48fe70696248c69644518f7a)) (q (ReplayFast.packedGroup 6 0x73c28a802f095623a47d386650cb21b8437281070f2112ee2cc83c90b6e205440b8ea90ece3a440f98e932346060c0be81228347016425d81da818716dc7548ea310263a440f990e31c5a175c0d184c10d7d00261d891c70186076c016800881cf192c063871f0b2e295c4fe871b01ce2962371ca2d11e2293a35fc02d0245192e06389fd003a29221abc6cd02c10c46328820c81cf1d2c527401d8b2e0072063c0e7018e0c441028a488623031c52283570c96031c35f83b712ce296452b85970b6a13ec10189e115ae17445168815102e21647518afb06211afe38d83568c971c7c1abc0c701ce2922063c357040a031c0738a5c84a3094417142758b3209d21abc0c701ce0d5c38d8a5c8c67442453145138eb23c5c14a43cd839240a46cf437d8522239c8ba4357818e20344b44353a00a344213ac4fb0ea9031e06380e70a26081410089e70b3222f409f8a830b660d5c5438811055e0ed438c8a8b0c9609d474a84e50d1e29bc50e8815102e206445983cd048e1e6c3d387671092196c32a82e305c2076c0ee86bf022a046c1be802d0c6623541a986e3104247f48204811840a20421abc205150608044f385990e32344454586851d2a13941ab88191466212413a8563143a230453f42758c9609d2460c6370d7d0aee0af82ba912708c4198488d887234b405f8b4c90cf277c1fe89f48a27031c38d8512904f139c08784d09047367c0e48bc7204d035606a8aa28f8b04144514513818e039c3e2820f1022144c13ac2751f29204638c8a8314660d5c54547c5818e172439380e714de039c063871915062874123896d15161a3c5834531936e301447a8b8e871f205440b8ea31d5a16242988bea818f039c063838f040a1f123fec9bf15351fd6293888c8f8b08044f3438f818e039c1c747b983ee405a1c7c38f151a25b44758a82871f3bcc101838e8e63197c3fa438f871e1bd638f89f4871f165c142895e85032614044897e818f039c0638281040a0e3c54646af840a1c82266cead0ece0ed421c87150dfe02fc0bc86530de90fde2c48a6e8503031c073821b840a2a0a0ceca3301122a2a066c2051519031e073821b018e03340ce897c819b166447583f7136a2a92063c0c7071e25f2063c59910ce23ac1fb8817018e290c33a91bc818f16641fb88191092205c7568767102a3c043cd88eb021e139c43385b314862b041de83b515f610e437f865b019a29f4063814b05c6134c35f8247104d06760ce82810e3e25b2140cb510e3e2a020cec599099a0a140ce8280899b2a8c5a8897a8437039c10d848b8e3e2a0a10dc599155e03ec1408aac81cf039c10d8a44887b16641d386e881cf122c21e821b01ce1c642cb83a904022b543748ada8917086c21e83a70b32298c38c85b30dce29aa21ec43d0436039c10089e2887b086c5318a6d071f16cc4d58526854f03bc33a91a1112904a60948c3484370a9c073821b071e08044f0438f800e0e9c5268a530b620e3c52c871923fa295a1c7ca530b3207642798543102e13343b3843d077a2bea188c589148d086e0738201054e278415380e704361ff4188848b103e1cf4527838f0c96295c4788a2c871f09d45238a57071e23c450b86af1459122e2cc85cf09e616cc5e243118e321ff210dc2a704360c447568a4f14ae23c43508a2d0ca646f2188c599102e122c527421b8e32252407382a70a0a0c448e58815102e3a8c756821a862316643dc85cf0b662f2a10dca590d42086c1a642a781ce0c4415346afa17205644e343118e320c442cb820113ea11063d687c50fd63a544f6431186221eb41b991ea8623165c22087ad0f8a1fac2b18e9506222a42220c7ad23d616cc55643738b62208a1b4c1b1202d0a9e0738373054e08044fb42a786e60f1c1538007154a2aec2d8816b874e16640b5878f092a3d32153c37310220f1c07382a7074e16641e38ac112222aba152c2a51f690a9e07783bd0cea422c85a838d054e2304357862b1e7e28ac53e8aaf06d216cc40d43739022039c220820106e627ac40489ec86e70dcc1e389f50b2e23043428f18888320441de88930e621102449c0e7102216d41d38ac3077a0f1c47f889311b523fe1de88c10d0a236e38e834c918314148124441800e16d454d84011d4638c4177844091271a5c556481181ce080440889df13ee275c4f6488d85122ab2408c3a90b320f1c4088a391486222634b8f18902316641e3849910222abc2d98f5690231f143f587b8901b298c4758a6c8dd316cc373c4e5136117c637484a681cf039c1f586e712ce25a41e385970f5a47542f887c512ca25c43f588590f9231d44ba46e781ce1ac427d86e7148a223c52c880d145a216432589891e9d20364478a590b2e475447a83c50b62291c4aa83488dcf0f1c27d86e71e9e2162373c93b147212643df8ead0111039e37383a90b2e039c5358a5712920f1c1a485b11ead039e38c80e70ffb0b7452c40e78ffa039c38c897d0b2e15523fec5970f5a1f143f583f714c6165c4a483490b62173a373c6e712f6295c3d687c50fe71fac2cb83f715591b9e38c86e7148e25ac53e88eb14e51b9e38c87f30dce0f141d48f4a8dcf259c2cb83f7149d191e2da83c50752165c4258eb70c8e30ac2ff87bd0f8a191475187eb1c620fdc36586e70d351fce16e859712fa2efc3d647ef8e32) (ReplayFast.packedGroup 6 0x19ec7e585db10b62eba05ac3130222118c02882010a2604b410885db1a22178c62b830f038a427c05a45dba12e31bc01d81028b472dfc5cb4513862604441f28051025a118c1088baf070a080428988128a9742f423b451384220f9462b8805037206cc2f1857b083a4712231c6af00a1009e2818099004e126a1fbc9e914fe069454c40518626044402883f70e3618b410781f708262d8a1fbc22d060a083c1db863d16fe040c81e42ed94621624521427587ee2a32028c31302220144378871b041e04e417683ff115a09d2176c6f107ca04bc098860905da344213ac3130222014438d820f02720efc0f183ff016a0c4c0888211077e0ccc300807305ee1a144118273942a288c4868a28816b0f940e986f107fe0e7c1088d1106660bac0bf829480a302d402885410acd09b611790c4816b02d4116c2030e4107f609781310021052e0a585eb12bd052e2f58866816b083c2cb83130222001422580510b620f940e98421102a3a8c14080bf016a0414097813103fa07dc13680fb045a09d413982790f46176c3a7823f008e11a445385b10296168c1458e531c26152c73540b5841e0f940e980b50d7e09b61db800504da11d404b809108e6185c25a8e5508c509b61db829504ba0a5c637825b004a08bc30b8021061e153a05ac20f076e00142a083e5108207fc2ba8581016a461c5fc8fb9066a051c7e540b58f9e24ec1c982a9001e457c07c8fb880a30c4c0888859069204e4107805101f6158c28780b5026209b4408828d218a027205ac10504ea028c05a8ecb0bb6179413c867b1dd61d3c87c427384ea09cc1168d9e80a30d2442c831302220f948a781b3037204e410783b70ac624ec4a58313022204e42cb83e5052e08bc41a88a30d7e143c02880bf0ba6144c40b89e90d2a28d24a5c09d128f00f4862493b8f9e15ec1c98b7e90f317b40ff41bf87ca074c1518879077a06fc09a459b951e0efc48482f90d3a166a47fc305077e02cc47f4939807a418a491c71513d515ee2bd87ce92231e0480d81c500e6367a337c66f12222e1a48ec2ab05f109a634f82689223139c337489b9d46226a484c39311260c6a483c069204e1f3c7f2840a91ff180419946098826182239ac9dd14421cd450a45118a22258a46dc3b10b32076a140c0fb0ba60a0440b48b38e16165c03e85d1102e1d9c75680d50ffa31c44788a3685030a04459886685033ab43b38439050122ce40b87670871229e4be858912d50ffe1c9830507fd226e4ca85891335097612e8294911717ac432cacf159623c45644841876e0f9410188138f022e5c3b0c3930ec120461db8b170c291e8e02a90270e9e1e8c05a4615826204bc1f281d3052e185414a47a38dd611da30ac2e9045e185213ac9dd1452258c13a8a148ed704b41f281d305460ef409a80ef16721c1a39bcff9200a1dfa13dc2a3077a09ea144ca9f051227c2259c161007e12ca1a9c07506a51cc656084e5155d1afe1548fb482730f944a884130b16078c45141118d7e1c7c06380e702721afc38d8731027e1cdc1038597076e1dac0888ac1114e27d2088c06f11be04444fb476b8b62284450989db135638ba39bc5970e6e165c508806f14251cc638d88110e620f64182876b0eca20543e487a30c7a0e640bc85970e2a257c32c89f48e6320442d887311d52165c40a80fb0ba12046508896110ca284a406ca110a2b14544fd47a3956625d48aa8ab48ed73aa48298cc112f90b5616a906a8eab264c551473787a616c42e782c3102a06ac7518a7b1c5e29f2398cc770f5e25aa35fc64b003a192c06386bf05ba284a35fc7190d7d192e07380c714060f4c2cb864a8e3b29bc8ac8a8c8d7f04e407380c70d7e07061e385b103811afe35f8a8a8baf280c63b8a6e861b007416442ff95660c3451d42c9951628cc2cb873701110a9e5389159154904e6153871f02710a260c38a3c8273039c06382a702720bfc55c8a0d076e145c2cb82c90e362bac61e871d05110bfe06380e7054e04e450685d70b321cc41db8ab90b320ec414d83d3039e3b1c435887310ea1ec43cb876b05fe226c81581da8e632e8c1648b988baf0d241038af715a23e245754139854e04e438f80e70e36165c1e985b711d2173c08e88151d46161e3fa8aae82730a9c07380c70e3e161c38d820714262844144887d1d5a02241db89fb0272276a2c3c71b0026284c50889fb0e62258228ac8f114110a9e28a80e7018e0a9c506859504662aa2153c515054e2a7a28ac007054f039c3aa82a710822a1a24cc5b7076a165c2e785150bae205a153c587054e1e8c3aa80e70e32165c24c42a78ac20a9c42c44998b6e43f42e7811d103e1cf424c82dd17391e8e2c380e70eaa1c6415f47558b0e039c063875516361eb43de8ea31652149c38c8b368eab15842c380c70eaa039a3c8c0c704151d56501820d054e1c644fd84990f7a3aa475189a513010a9e2828563054d161e06380e70b0e2a2c3d18a108b0f039c0638755003a161c2728a088b0f165c1e3858711151d5606380e70d7f1afc50143118622082a35fc59705922a0a2a2c65f0766151232cc4fb0e7d057608e815c822316641e985b7058623a42e780590222205c7568ec711a9192e474811d1505175e3b380088a2b16dc2cb802f0b9e205440b834b0ece0ad421c41078b2e1f2c2db8a9307ae))) (q (q (ReplayFast.packedGroup 6 0x1f62005c3130222002c01e812d002a001c1f280df006e0bcc7fc80550d8a159c04c805080ab0c4c08883e5007a037c0058015000e04b41b981bf0e3e1c641008ae7012202d402a903c808301045214055802a0c4c088800b01be0804573803d006e1a140038373037e1c7c38c85cf102a205c7518ead0ffa015426c8aa515020f2c1a64055802a0c4c08883e5007a037c0058037037e001c1b9820115ce04b417985cf102e3ab43fe87670e6a159c22586c50e321c7c04880b503623fe434286b1027e079c16c815b00aa0254366823f014e17d402e847902b202f202ec5cf102a3c0426884cb00ba10c408f8753106618e47478d6f1fbd02d63e7913d016a3ffc23240df801608041898111001600f406f812d151e216c11883e507260e141cd81d30a9e0ccc231830f0331037e005820101bd02d62e88815102e3a8c3b382ed016a1cd206fc015001600f41898111037e02441c283930e3e1c640a38b97066605e481e809b8b2e001c1b985cf102a205c75187671d5a0bb439a89230ffa136405a4091800e0a2201ec3130222002c00a803d000e0e74047c0050e41022e4078160809328dc76389ea807b002c00a800706e60804459400b862604441f281d3001600f402482a3100e19b42644049802a001c1898111007a1c7c1a485b100163cf438c866f0b2e174440a8ea304ea0bb43cc80419ea22a9201ec01500160c4c088803d05463b3c7e48227124d00f60208015000e002c189811107ca0124811826d007a1c6c033812f0022083a033c3e505e61284108828d02fe0cd2024c31302220054005891f000e01041c2839306660aa42b385d30122205c300814a808300540058313022201241518229138e3f24033892701be01040988336809300f4189811100160124033829505e2344201ec015000e0dcc3908015123e080c01e80b880cf0c4c08883e5002a002c17983130222001c891850d00a304e414b40498626044400a800b0a1a0e141cd861506260444005825d0556005442d823106a20aa40a380fd03da01444b88203007b032c140400b802a19bc005803d062604441f285ad011e408a01ec015000e0c4c088800b0e3e1c641f2803d025e04c4337808b00ce026c024815b16d6285451587991439056e0038055027346c42b34067862604440458131025e1c6404d8066811704c409783bd060e46b442b88ef06e1019e7c9866f000e1c7c1a485b10e321b1c2cb80670bc2022c45580b58b62174440f873d102a3a8c13a84c30f3229f204dc2e9028e367c008851080cf28cc16e8a42807b005433780150016019c003831302220d242d883e5011e0be417986c11ff200f482b80551d3a022c50a403d88ee00f2033c3130222002c1f284d500ce023e00a80070626044438f83490b621c641f281d307260e141cd82a30552083c47f85970ba2205440b881f1d461e5439e82ed04ea0e941f990af0cce0c62045cf511441019e36282f880a3001c1a485b1123e0a8c15480fd03da27244b68965091e05a2005c015000e002c2b3403d800e159a005c015123e001c1898111001604bc098850d06e600f430b80111f1a0dc405c80cb1b9500f61898111001604c405a801506260444005850d000e0f940a3803d08ee01267918ffa807b415c024400b862604441f2800b007a358404d902307260e14199822d1ba500f600a8007062604441f2815b007a00ec2058373227a01447c1400b802a001c189811107ca002c286806705f20bcc7fc86850a1a247c23b9057085201543058e9d04e5019e15182a910b603f482b81ed08ee258c7fc8d9e8017005448f831302220f940e9800b0a1a051c58782f90f9e07b4342853312e225ec4b286610af901461df88b2802b0c4c0888051002a04b403384630bb6159c013c4630a0a126c04c80dd18de0a5412d91230042009c364830f0721019e00a8201062604441f2808b00ce251c0508bf9231e408a033c313022200540458051011e0804282812d16220f942398067006e3f7436084b481170c4c0888051002a04b4282816101d2176c2b3812d0a0a058407485db04022c441f28067006e0bcc34f869d1ff2182448b8335061205c436a406787260e1442d85a322be1d3c43c401580a20c4c08883e50272022c34a83bf0b56104c117809d002a096c7ac902300ce0a441c98935106a0ccc2c081e1103908be209829504b608ba045c3130222014409c808b0122025c34a822f8f822c84008408b852a0a5c12d8025045e022c1df861503c6004209cc31302221a54592813900a22c4417b84b70d7e159c5928d9f0dd6104c0fe8139077e0f942a5847703c21d3c20b862d0662092480944b7862604440288695164a0bdc20981fd02720d242d8871907ca165c2e786f91136205217bc41303fa16ac09c83e50146450489e89070a0207fc1c982f70b02228436084b68df3078c20986bf03da22841c983090c2e0be417982690d3a1bac48b85668d7f14042b3469581160142316c7c1122224d2304c5030e9e11dc0ac86f88bb704b41f2914f037206cc451851381ca1afa231c093132d051e1c9838516fd02d681390c480a30c4c0888051025a08143b580b5060a252405987210b9218b424690190362096445780e51f6a17cc0a381610df243120a3c5030acd02d605a831302220144096846304221dac10083e5028e) (ReplayFast.packedGroup 6 0x2c38f8311011e1c64005808f0e3e015401e85970912031405a85cf102e3ab440a8ea9062604444a281a1207a02341d486a10bee067c2ff8a77015f073c2e788151d52205c1eb8f1909561f7c4a284110c8a187437085470ff63e9c26280af0901015604785970626044438f800b0a822dc405c81b5018a015405ac01d151901562db85cf102e3ab402a88e9102a073c2a08f1901aa0ea435085f7033e104405a40d5946629bc54183b306961f2c26086ff056a25b428280ed1b95031650982dd140502e62cb870b018a16dc05c8a8d07923d5a05cc5970b6e173c40a8ea9102e073c38583d7017225143ef841114662a144f38059093103163858a130c76280a05cc5970b6e173c40a8ea9128a1f7c02c88170ece0ea40cf86fb13ca29d445c8009146102d62ff85431e32187436586450ddd02ce005820a814f18747568eb90d963ab41da8d2d1d7210443d885ff0c8a0c0a04dc9f5030e2902047c0a70b6e0c34053809b040e023c28b8597016625ec52080b515660e642b28a7b152e06ac27b8108816b0ecc46c81070e362b02059c09b014e023c28b8207001602cc0058aef0c7902ce2cb85b7016603ec8f98109146102ce2db81ab1eb623d4518408f8136081c05385b70626044416c871b0ac2023c4bd88d914822b0407d877c811f165c2db80fb23e6174452188171d5a022404740a78016284400585148137002c105800b0626044438d809b0b2e284452089f515820ecc4658a7b158228442db89f507b620ac4d587df21c62ab42608b190ba1026e005871b0b2e145404d8a430e9628e204dc00b0a2a026c4788aae8137165c189811107b61d2c385808910d63ab42028d1914e5024600382a7153d023e51d8a390b261d2a046c71d150d01e63a58a8280cf29c44008a3080bb26bc503405587920f3c53740518552049c24280dd017901260958248807b16c4471402784620a4200bc0e5096900562c0857501d212ca008c30510622862005c015062604440058017000e00441ce81bf011d00460028027026204bc10786c30021009e0038005041e0c1c02e88ec802f0c4c0888015000a002c639876b041d00560058015002e0c4c088871f004e04b47c98d01041d009e1898111009240f402483050626044405980151e7a002c1b48017007a080404885b10b2e0f940e9802700420aa426d86c50aca0d842e7802902c2205c50c80bf0ece0e840ee89eb00a2277a013c2f5028e009c17c4049802e0054005803d0402024418981110e320f9402481ff0afe15d42d885970aca173c8ca8815102e05e4751876705da248c028c8511ea101261898111002a0124547800b002e001c1f2876100a20bcc17c80730d3a07140c690971eee0212024c017002a00f410080910b62165c18981110e3e1c641f280b507260e141998179013500f600580150e3e012400a871f002e001c1a485b10b2e1c64337820f0082174405c838e804f469c1c84017802a0c4c088800b002e0ce42b0803d025a009c01480c500ce405c02a808d04b601e2033c12d151e3cf41f2876100a20bcc03981c50a42063428281d3066a0a340b081f9094501461c28f77121100f618981110016005c19c80a7002e0c4c08880150e3e002c1f281d3041e0efc476859b07262ce200bc31302220054005803d025a0f9402880df002e405c2bd826903fe15fc28280670ce209fc12486d480cf16042f691372179005e18981110016005401e83e5025a014406f87190ac2005c28282010ec22ebc1c2885b23560ccc3a78c990af645242b280731b3e287c2cb875909be173c56584cd102d00f638f803d00930e64107403d8b4e0f941078193082623740fe8335175e1d3c07e401580ce002c00a82010cfe165c102803d0b6201f42e888170ece3ab406a80490cba15942848e5c81fb088429f40178b6a005a033c3130222002c00a8561040204b41f2805101be1abc10883ff1a7e03f42e486f107ca04b402885610b4e074c08f8021235214840c683850946159429f9097084a019c0b0411fa13e3d644498f770bc503f61898111175e0e148d5893b0666452403981791b3e165c43288c3076a03e688581da81bf04b4182836901660156289802080a3169c20d819505ea051c02a853f0a3e01da00ac051000e247c2cb83490b62174440b8ead01be00543fe40df80a2247c00383490b62080c16480b9801634044ae8007069216c42cb831302220f944768f93161e00441ff91150f120102053c7b90b150146189811100160144209856104061f04476858b00bb0ffc3904051841e002c1898111076e46ac05c800b076e0c4c08891ab01be1584028871b00ba029c1c9858110523b8c774915b017e0a02053c0df07ca162c02e87611269017606f83e503a6224c72a8333066219ec19682a901f200848ad8f590b021a9c49a914904b9014600580df062604441f283b70e3646ac05c856106e603ec2cb85d1102e01441c980a700b9037e20d8195161e1594287900e81730edc1f281d3060a02cc31e833116fe171a053c58b10523b8c124405d86120e4c8d583e500aa162c41482f312763b8c09991871d89015620d8195161e0b92028c3130222002c1db91ab0ac234848af8b7f1116106448889350aca143c2f6403d800e2a7c55c8a8713e20b0451e40158b2e174440b87e70ece02e406a80cb0cba)) (q (ReplayFast.packedGroup 6 0xa24097888f132608bc4354289a2b206564478a7a825f0e8c02085b7223e3a9c3de881522521d1c061c36b145101560a5800b0082001c02a8a6722b20ea452d812f0df616a45174055854e052c0ca80550082001c06189f113aa1aa453b865305ed030e16c80410b6e001c0618289080106560a582d90082065426c8303919220fa097c14b025e0d1435442b58e96298a144cea714ed08be8ac80dd0d2506568ac859507ae16dc0e785d1094e20547548e910a8e3e9c37d847b14e5052e020814b00820654150416982d228ca0cac041045e01040ca828906da002c53182a700820e8c57f4289854e01040038a530b6e073c1838a4f0ba2129c23d88150fc63aa42a38e9082972a9452c814b155d08be33b8a4c825f4084020c007001608bc5038a0d13fe16c4097871f008108be1028040830f061c552416b800e2ae449582b48083002c003816b140e28344ff85b1008204be4958a10808305ac181816b025e27f400589ff1406001c5068a070082047c50089d513f6017443b822f0e7a28141bf89cf13f104be005816b13fe280c1d18007141a16c45038595025e05ac14483038e32284a144c16b140e18fc501416b8402010209ec1fd15090106020820a825f04bc50840418016001c020813d14ba278c5358a6114ce0e9c3b1413d82d6165c003813d06e601f458685d0830f24ac560413d800e27ac4f8813d13e905ae54082c9151604f62d8892a825f13bc4d84119949a24ac52b40a9874626c202dc9eb13c227dc09b89f48083165c0058119008229744f18a6100b6061c517405b801604d41bb8a630d0a29b426c91ae808304f402d812f000e0a242d88597015201040b58aa503bb0f2c0edc11508410106020883d0ba105ae18684d9155e28e408f83cb14e6242c79e8a228153165c4ef89f706061e6202dc007026a0ddc1b98685075e016c54088bd0592279c5468a8309b224c423d8401102e445c78087671d5a146419f405b8b2e05ac02d80a909b2231c55240a9918e2aba02dc00706e617448d78815102e2a9455d88df155e3c043b38ead08f6016c0ee81db0dfe3ae426580a9005a05ec32b86630db21a420b5c59713ee0c0c8d741198232048a097ca811466061c4f341198e32165c0038373023617441818307025e2a94540878302322a6a097c931150623840b5411b902a205c40f8ea30e7a0c640978a8d023627da097c3af0a4e27b40978a828633207c39e8817075e29244f0812f14b10c462e49018861b001c55484d905690c1e1cb8a4c860727ac26c89ec8247044406389fe81ab0f242cc811501a9046e1e38114823322142934115875a205c3e3881e8103045408d80808227048c262811902261f8c39985470da2146a17bc3a916a50bd633a8895055603bc81b42e9968a1e12117c5b1045d0b862d9882685bf09dc1e642c9800e2a1a158c5a705610b0e1ef90ee85830f1c17042bb8b720d8a15cc91f01590ad60038a9e807300e415d42ab8fca1de2154c66f015901f603e80ac832b0f240ca42a78b2e02b2088c31302210a9607182a48503170c3be427b87961b4a139c2f10f1509b6252849c84d324f4052425d83660e22124c1f7134d08fe345832684730eb42c9818501f316dc07c4233830a08e2117c4eb1ea108b60fe8c0a845316dc47a873f0ef9089e37d886a836b16d40da422189ce2c8a10ac3c9074a0b7c8fa815b0f7907f624887c8837f1b748cd41b587961d020d1c38303c906561eb83d3177502e605c8b908327131c498418d8eca1d9c0ad91ba830716643cc40df81be41c20b4c667005d05961ea89ca82b73aa4751894e8297165411940cf929e1742047c5b70b32173c03788151d52251440b87670b320ec446d91c7019e059475481cf07ae085c047414786f2364209cc3d3023a137c4a040c3874e087406187bc82630dac343412b874e0c04095403d86ca00f2062c0c5133904be6e0844682570d943d041278d1a244a08fc5891d2e0872084cdbb10d5041e2438cf281fb0ecc47e40af805e199405740df9d5617a206ec3a515fd030e2db8599033e174424b83c9018608541a540d587920ed42db81cf0b9e43f4161881700b21d9c756841103b607740d186fd0dfe12ec0c180a90bfe14bc1bd88d50ff220dc23e847b0cd103164dd88f1136d02e660588f1180102ce43883f2811f1d2c4a281230fbd0236273810d128100f60d58824801700f41898111016a002c046800504160f7c15181d10571023605a803d077a0c4c08882a30016023c05c908b068e001c2cb91c301661aa432980c5011a0ea43e840c5800e28340628a028173023c01e8313022202d41de82a3001603f402480070b2e01f41b985d1102a205c75480b901d619e43dd8ecf0bca1a8c44f40b99d5a165c00380dd017203547488c7701be1c4a07ec08f0e4102ce04780b281e306ac8ac810909de2b0206fca7b128629c206ece1513e1035650387291421031650986df140102e62eb89e71c2a1dc205ac00b041a023e01e8313000a0442024c6f107ce3cd41de80ef00920e1c0784049877a0a8c077805104f60b4c16280490041019e3248a80807b023c38c803c80ab001c1b98a9f147a254c554403d811e002c38f803d016a284a01ec597011e0c4c088871f007a001c00591c30b9e205c756805d07ae0b0c0d0903d011a26a4033403d811e) (q (ReplayFast.packedGroup 6 0x9b4164c3e90de20f047bc82bb85460754134416b8e361ac40b5826d83fa02e20b5c71b0b620a842d584fb0b2e173c40c88490eae205478081d106261bc47bc80f7075e07f48e68c01176e194c087816b0d1e13441368b32854324ac540427b83fa26e2079c4151365038605f80f301c21f140a44237946644344f3421b917e064429641dd8e36083a0edc71b041506a60058a2f14d623c45314193947a2ae44788aa8830f25ec478897282fb0a8c1dc8eef070e26f20b5c68f10da0b8435e80bf08f2194c827858e82d329044ad8a3882cf1b8c52b414b8a76159a05ac0b512d104de130835e826b43ec2cf8ba082671d9c5a741318aca43e2095c4fb09e22c9a078c3671605029e0a9812081370614512408f98ee29cc7a98a4681030804040800b011e02040058a630102031c00589e30d3216640e6801d14d622d409683e50b62010427288f11d2a263c8e68a2f102a205c53686530caa196c09a82a310061d9c756821105e610e438a90df034200b404d8a6502fa15c42a686d708fe1a4204dc7670e2a05e470a838315d203bc17284190a6a1b54099408f840a2972040c20100fa0fa42e486f10b2e074c00e85410082023c040812d040a084454189e715160d4c11988f11d2a2a14519881701de0a8c6e088f705e615942ad8a7f02c2234422e4081811e029c0408233040a2a12040c0a70136023c10d83af0b2e16c4020813f09ca3a548e688171032194c3b387e1109210e438a80bf005a05e40bd82e5081e105410288bd149229fc347842d118203c4040846081e30aec3f68e94814f023c078409b814e023e03e8597003a16c4020808f03fa02a4057809b01222a9a04dc5b100fa023c0fe8041003a02a405780510b2e026c0958a73078a0454279412b825a084418887a50be63c1451185e306d615cc1fa8a390f7e08dc47b40af825a0844020805107d20ebc2cb89ed13de13944788e95239a277c40f865301de3c2c39e82d1043a27942f98f05046e178a054c9f5156607340548a41015e29ec310812a815f169c096821100a21e942f98a2908360dfc3df87671d5a04c438a40a9825a08440d0805107d23c2c15186a505e6091444e8a7b0be63c1420d85e3046a0caa047c5b1011e02a411988f313d902a604780af01522a9c21e8a508153165c04885970b62293c05484f5025d02be04783af0b2e16c44f686e713c1023e00e85b113ea295c1e381da80fb080400e807d015e023c078820503fa0ebc2cb83130b6201045468a83150a1a2c27288f11d2a169c8e6872b1466205c3298a6f01de1d9c756847105a21c546e4813182f2223429f40f1840a279a057c07d0b2e02bc10280f0825f159454840f19506046c74a40af80fa029e00e808f840a2a2a03ec597003a01f4047809b111e2aba04dc59701232c3474a408f803a16c40ee8ac08117165c03e83eb0236174439883cb118e22143fa85fc80fb27d44fb898f13d9007638f801c80ab073418b401d80aa002c00e871914d90076005805514ba01f4100801d13fd01f6005805514ba0f2c020807d011627fc8ac8a5b011e1bec2288a2e81170154005804114ba0f2c4f1807d074e07342d8805b145e114475190c70e1e1624342803705321ec43b4888702ce029c3df407d8f22015638c807d00aa280c546915914de0ebc02084890116023c0578a32811f447c17a408b80fa01541508a0280fb015400585b100820e8c03e808b112e02445098a43007a29f404782ab026228aa048c3a30082122408f8091013602be2cb85b1015d026e08f8041112e002c518808f0df628543de87448123010444b800b140227ec04782ab026227e2047c89704b20a441be874d116d022e0458a1314b21f4c557408b8082141413d407d8416015638c804100aa016c10085050b62165c1d7807d13ce28cc5468a8303fa2a1400580410b9e00bc40b86530ece3ab46e091c7114a15941fb80bf09be19f203ec5970b6201f458685ce80fb165c00585b113ee0f2c08f89e51e7a0cbc3a0405b825a0f942828135054603bc44a82f510aa1a7c04582f280ab1c6410085b10b2e046c2e7404180821c6c02a404180aa010402d85b7000e002c533871f02d5016e00582a700aa01042db807d00b60f6c0478a6114da29ac078874714b63c4c40a408f80fa01042db818700aa016c03e820700aa010409f8091154627ac04782e7146d02462db80911256026a048c3db0b6e0a8c38888150e8e0b9c4fa405b80fa002c02d8a6114da29ac09b80e680b701f402085b7030e015403e80410b6e0464048820700b502460209159054e015409f83ad01222314551868d21ca151461f887d0352260c8cf409187a616dc0e7813714f610041ec8ea91d460ca40f982db21c501f638f8055808216dc005805515022974048892b1515015602a807d0016298402085b7075247f43f7407d854e01041d1809100fa47d2048c71900ab0104005814b00aa2a945468a6d0b2a0e8c048850b158102460208aa501221f6c5214091808216dc0038abb001629b41d1803d14fa2a944ea89f703262aba02ac04100aa2a042ca809100f22a2a048c00b00aa297454083af02d2015402082c922b229bc540814b0b6e3a9c4ea840113cd01560a580410b6e0a9c02a80910df620542e740558016015409782f7911e29aa097c055054e052c02085b702d6) (ReplayFast.packedGroup 6 0x33206ac1bf154d03362cb80a900de031c06680d501ce07f408880f70cea25cc4ba8bcf02ca25ba088c0a912da25cc404897081cf216406ac96512da275c4b940cd815216d403780c712da2d744bd40af840601ba054c08f015227dc05780cd12fa035442c898c81ab023c0578a8d0e3e16c404780a913ee02bc066897d00de031c8678ab50b2e2b0427d85d1102e37042b2850f1c79033604780cd00dd02be047806f018e02a44fb90cf156a0f1c08a856109e62aea054c06f018e0ebc05482010b2e023c4be8aaf0b660f1c48140a983b2079c0478ef480df01bc4fe806f0152044405785970aca28140b28a08815f27fc5058785135a21aa054c0d500df02bc03780e7015104e60ad908c81cf165c07389e10272293c3a58a57003a064a073c8b101ce081c41f8a488273166407385b714a2167c0c68a4e815302a4037c0af027205ac1b6811114c6433c553806f003a061a037c36d00de2ab20b5c139015e0db42cb8111011e27b45318207075e2bfc15f41398222165c0478a6d155e3d4c09c877115323ab42b28bd682d3023c4fb4167941607f44ff4123875e16dc0e78815102e3a8c10b8ead0e1e1c3401786fd0dca1b8432286db0d35019e38f8066815f3d0c057410b811e16642c98af2815f262c057810b084627f2085c0af01ab023c50940c587461732057c0c514ae02bc06a813b018a293a06ac0a9018b02bc06287af0eea220c475808f0b0d03160478ac1015e1ebc3b98739021616dc32c84fb0ad63e940478aae815f259c057836d13a216dc1e9880b11061dd416a81f280df165c03740af811e25f2054ca59011f1c64005808f14d6023c0d481230152023c05783e7018a04b410883a9054604b41798073008202045318a670b6613942ed81bb239a25dc3e740c5824602a4157813f011e03142cb80af05b227fc4f18a6301aa3a52091c1dd018b023c05480c50082030c0d440c5811e06a405780a907ce023c38d86f10026216415183c10b6203147bc81d5041a09b413440c592422982061c3e70de216ac06281c0815f1c6c0478a5c8153023c0918111011e039c0548a6b121e298a054c08f0e36192a048c2a5042203bc2f9841b05ca011c168408f8e32030c047816702d6165c0b48041010202bc86780a901222aa42b08aa6815f05a40b5859702ce030c04789f513da16cc74a8491015d05ae0b380c302d202040b590cf02de06442b08ab8832306440c9c56114a5064621e81878ac22aa20b7ca51156610f4553416b8b2e059c04789f5088227820b4c08f03b9059e047871b041e023c38d89e70186020454390cf0233158454240f382d60ada061c08f03b502e618a876e811f1c6408c82010232010405c8313011e030c2b08193018a061a061c119008216ac05c83130de2030c1f381c1101a16dc1e4875105fd030e0618a11155a2acc1748a568187165c1d180c314121ba44fe40c38b2e0f240f086dd1265023e2cb8119008202e41d183130b6203cc04780c5101a0f2401e816723aa29ec3d280c31035059e2d88119017228c43d28a1506d6206a062c3e70b5603b41e088bf0d8605541518ed30322426c17982732185023e07980b907460314047880d02ce073c1e48169049a1d7a062ca11155a1f4c52b408f8b62165c05c83a3011e282437389fc811f046402085ab117e062c36185b101720f2445d808f03e232fc1f181a1020a01c41af835d018a09ac1c9875c81e707f42d88119008216ac05c83130de205bc5598a0b07c603cc0e081e194a2243c55341c187820aec45f418795522ae4506890f14a505be1d18a0b007a29d208cc719030e0464098c561069104660c38787023202e40b78597074616c40988a4119062a8c0e08a5701f63d3c2e883c5102e29ec75683111e0a1bfc2f1865308320782098c1870f0e046405c816f0b2e0e8c27d892b11ea11ac4d88a37078a28b40988a30830f1e1c08c816f1a221a140c3822115661e143f988748443165c27d80fc830f28ec3c288750fd623e451c416f8232061c4b2413186223c1434285e308320784329857c82331c6411088590b621e1c05c83a30b2e04647bc80f701f6174440b8ead0dfe194c29d8130823321642cb85b107460ae42e8881f0e7a08742e68119045a29ec0b7837f145108b610e892b14e20fd40b7836b1441088638c878710b216c40fe822d017208842cb83a306262acc27d89b105922942116ca9d12562aca110c85903fa25d20b5c4f1044103ce1e482fe818b0f8c46b40b98172080438c871b01e61c6c05c804101da0f0428e83af018903ce5418a3311e22a2a062ca0315062a2c4ad84e5239a3b7452440b981e61584079871900261c6c062859701721e1443a8b4b150503ce38c871b151605ac38d83490b621e1c15080f3045a09b413dc8f51465078609881e10dee15942c2850f232d09b61f485c91ef21eec361818b0b1624d45b18760845b03cc38d83490b620a8435880c5136e0ebc2728b35239903ce38d83490b621ac40798531018a139c8f98a3281e71c6c3c383490b620a84358816b01ee03cc27d8597075e17448e688150ca63c048ad84791a221a1454182e1149103ce35885b1133e26dc2cb83af0d1e139474a91cd102a194c780915b08f2132c098842d01e505ae38d834902d61c64116416b8f0e1c6c2d8827b0b920c4c35882a102d6))))) (q (q (q (ReplayFast.packedGroup 6 0x174440b8ead0f0a01741a4871f0231017640a8ea30b2e003400986b100be00f403782d9011e162413a820314020f5c046812280871c7c009400d80be00f409f800d0b2e245427384f700860d24548855f01a9010e01e805f001a165c48a84f709ce07f40978aa6801b004c38f803d001a139c541400d807a04fc00683490b2e017c2da85d1102e3ab43c28118801b004c01e800d09ee1c7c066856514fd0036009871f001a165c02f85b50ba2205c756804300261ac4005803d027e01bc16c88bd146603341408565140629fc79e8a1d0476028c111807f1b35010e0338012801b01bc1ef801300be16d401e813f0546225c02182a70552174440a8711001a1c7c501401380be00f403782d90026017403b819506ca02a446c864680bb00f409f80af01f601e452088d9007a017c2da808b00b902be03c801300be16d401e84fb0b2e23d4518872b0d1628e203cc01300be002c01e813f10b201e427d80af14b6165c1e885f080f300f409f88590026017c5458a7b22b201e2057c03d027e216402f85b500de023c27d80af01ee165c1d791cd0ba2194c40a8eef1d4609d2057c5b5054e174440a8ea30b1224ac53840a9911e017a03bc00b05ed004e01e813f01f6004c5f0805e802700f409f80fb007a017c2da801300ba01dc46c8a410117165c114807880ef00f402f85b500260174101880d027623d451c405d84f62a2a009c05d001600f409f806f002601dc0458a5c80ef0f7c1e081d105461bcc7bc80f71dde0b341628025008e01dc12081d51fe243ca045c05d1ef203dc01e813f10b201bc1ef805f0b6a0334545820d0d86062c1d784fb0b1647340f186530be645348ad405d80be16d4005803d027e0a9c15c85d1102e3ab402e891501510176153805f0b6a00f409f82b90ba2205c756808b0eaa067404582a700be16d401e813f0572174440b8ead00ba0a9c2da813f0572174440b8ead02761ff2045c03d027e0ae4153805f001601bc0578a5d095a022a057c06f05460a9c02f85b5007a04fc15c85d1102a0f7c0578711040628444958a06815f0a84545405d84060172054ca6b081a2982045c20313fd01e61018a1080bf002c01e806f011e29b402f8a130b2e0ebc03c8aaf0b66139c47c8f4d103e0f1439e8a7d06fe3cf45154079811e24bc02fc03d027e079c106803d0b6e023c02f8a4311ea1c7c560405f811e002c53683af00be00f403782a3112e324c560865309f647ba02fc5b7011e002c536803d154a24ac56080790e3e2a32006c3cb00de0a8c1e0813f03a20f7c04580f310c61a1488e8ee700be1e4c1328267001a215c16286ce811704ac48a4079827e023c3db877a80bf0a8c1ef86f31dce099c4e284b1059d00f62cb808b00f2017c054803d001608044ff8a0d23361b742b08a0a80bf165c00580a9075203142b2803d0b6a033c057819f00be174426f8a5e815f033c054803d042a033c062808b0082031c2b2806f112e01e401e85b5147a28d40578a30819f01bc005803d01520b641818a62818f165c06280a900f200f42da808b001601bc4478a6b15722ab41d1805f0abe29ec06380af84ae02ba062c03d0152022c020800b00de165c44780c5112e033c06e8215145d03760458041007a02a4447806f0b2e031444b80cf042a037202fc3cb0b6a0d940cf8c2b00be45e206ec78d1475033e0058aa70f1a298a062c5970b6a002c5358ab3155a1e14435813910e902a603c803d0116081c5438201140615842cb800b14ba16d4542878510d621d47548ea30fd6033c5414079807a022c02085ab0016081c0378081003a01e44ff8a031422047c1e5859702ce28048ea821b13f501e6045801d007a01042d5806f018a01e4144821b0b2e02a2063c88f152d01e6045801d007a081c545859700f10316045801d007a01042d5800b040e01bc2cb80cd05120f7c06e80c5018d03760aa802503810336005813d14b902a603780a90aa9031e06e8a3a818b01bc3e480a9845e205201ec08b0016081c0478a6d151a00f455d820114262abc05486dd156a157c54c84df0ef502a6045808f040e2a341008a1307920d0a01ec08f0116002c5368207151a0e8c03785b1010200745098ac1007a0f2453e85971176475465f85571485022e047897d0116080c4b0859712e61d2c05440af89be3bea044c08901531c7c4bd408b811e25f44b68973011615944b784df17c1022e2cb808f12fa02d40df897480df02a403780c7015e294c045820313c2433c2b08a50811702bc0548a53011e29645278a49019a27840458a2d0306137c52580c50abe2942062c0a9019a278403790cf018d022e05480af14a6001c06280cd1492023c52c808b015201bc06380cd13c2433c52840cd80de080406240af819a1c7c073806f010216c405480c7011e1aac52c89e1015e17f407d85990ba2205c6e08e810aca143a073c06f040603360378081018b02a40478a59149e259c52484e717c102be054806f018e27841198a50815302a405780c5019a23ac4f6859911d60a1438f8aac819b031405780a900de08141ea91cf111225ca062c0af015201bc063808f0b2e046c2aa408b80de031c047807d0b2e16d408d85d109aa022c33a86c90d0a231c2b089f0815f01bc10180a9015e23ac03780c7150603143df8ead0f0a2a9c5f084f7025d02be057806f0402) (ReplayFast.packedGroup 6 0x1c8b941e7800e2fea0f1c007043d078600382b28177001c05d41dd800e255a0edc007141d07660038a3e83af001c52a41d5800e2b7a0e0c00717e506fe0038bec836b001c61841ad800e2ac20d5c007181106a60038bcc834b001c622419f800e2bd20cec0071589066e0038b14832b001c5894193800e2c720c8c0071511063600389368317001c5ff4187800e30320c1c007125906060038be282df001c534416b800e2f6a0b4c00717d1059e00388d282cb001c55b415b800e29e20aac007157d05360038abc827b001c4f94139800e2a5209ac007161104ce0038b9a825f001c5c9412b800e2e7a091c007144d046e0038b468233001c5a04117800e2c1208ac00716b5044e0038b5e8223001c571410b800e2b6207dc00715e103e60038b7881eb001c56640f3800e2db2074c00716ed039e00384fc81c7001c57640dd800e30da06bc00717ed03560038c0281a7001c5b940cf800e25e2066c0071781032e0038ad2818f001c5dc40c5800e2be205ac007188502be0038aaa815b001c5f240ab800e303a054c00717a1023e0038bde811719cc8b3408181620534842407d879613fa03cc39106360be203bc007015901be276819a802706ac75487a70025019e2d283a91ed638b40f4804b0f7a1efc36c86db0caa19743cd82170ece1c540bd8181063a1ec405580d70e921c8c3928821022e1a24128405f8e5e07c202ec00715ca433c60d40599c561bac71d4041839e1ed201ec3c9074e168201bc00717121e145cf4035800e45b45f2402f83ae32fa00ec00706e900662ce91d4801b0f14006401399223d841a7400d875e0fbc313856d0359002e34186fc801300d4003c00b005e00f4102802f003200740068a67000e15845324007805e00344ff80130b6a001c2cc806f0032010400e8a63031a00f401b8a2f116a0ed41ed89ab1056253c3ef89450ba2016440a8d190011010e13f86c8807b010c017806f00ce04b402080190a0a00740068a5d14ce0f2c2ed870901d226840b0831f0079010e017806f00ce04b402080190a0a0074006808f17ce2f742ed870901d22f545ec8161078a00f6425865300710066017803d040a006201ec013001a29ac4ff800d000e166415a403781de246a017c007005e00dc0068633145d00de021805f000d00ce1568078805f003405a40198026003403b8a5c800f003400389e28027023c536800d80de00640068033002616d401e81cd0b320eb42e78815102e1d9c2cf807d00ba0f441808f190f621a1414c8037005d01f62da85990b9e205c3b3859f011e022c6e0807d034a2a142b08a8680bb0814500403d8066006401e800d002616d404083d1000e01744f340818b6a001c56e83cb00bb0fe440d4013803200340198013075a16640478a7d14262abc10285b3151a2f644ac4033801a0064019813f00ba0f5c2db800700de27942cb85cf1e3223a41d78815033e1a14082834b13ce0a6483e405d8b6e073c03782d90b320eb411c80f90b9e06040bd8815102e020409940338032001c0478169047200cc55a400d803204fc03782d9001a16d402e81cd0b320eb42e78815102e1d9c5a790750b3e06040bd808101520814017c04100de282c01785610ca62834044801d101902a603782d9027e16d40e68599075a205440b8767169e167c83a818102f60204047808b00fa1c2441e8a86811720f450140819d463aa41eb87df128a438c30182170225017600c805d010200f2044c0ef1ddd00f6003803c810301bc00685b50df62054210405d801a001c2cb805c80cf001c105403d840a276a006c0190026003404780338066158455d40338b3201bc047801d09e60204560881714261d9c75684c7169e34b47638a8d017e194c7778a42801b004c00c806f001a023c55a8abb04721c245094019803200cc01e85b500ce16642e78815102e3a8c3b3808900be04c4047858905da443c4b540898b6a16642e78817103e1cf440a8ea3000e023c0458dc1034a08dc13a885880cf00640988033007a165c2da85cf102a3a8c0038066807b0064021803d002500ce00c8007008600cc2cc83ad015216d42e788170ece3ab45a79075017e05e402f802f114a032c3298089221a28dc17285650e9a28d427b871f1da10226756808912c902a600c8043006600f602f803d0261017e037885907722bf4279403380860ebc009802f0066017c00389df07fa1bd2019c653000e01bc38f803313d619744fa408d85460ee42038267046a00ce1568032811725b410e896a80bb01744f3403d811e16c44be910d148500ce03c82088033001c2cb806f007a16d42e78817103e1d9c39e808b075a2d3c83a859f017e00cc0178dc118da194c00c8a3b1dde034a045c007007a1e344f7407983a60f7c15183b91dde0e7c07a80e30616162c3098020807b004c006803d0eda21dc0478bd680cf16244f2405f800e257a02ec3cb0746001c03781b51e320cbc3428928801b023c0064043800e083a01ec859000e042c047813512f9004e0038168801b08cc55a400780be002c003804305ba2972003c0130d62017c01e806f001a01742cb8007112e019c273806f05b229cc46483650c8d019e2da85d10f32207c3408a30800f017c02e800d007a04fc0038349023e29c42788be080bb00f4009805d09ce122a02ec5970026017c2da803d027e)) (q (ReplayFast.packedGroup 6 0x7fc2c18201040a074c01283c300ee014400a802106163ddc14f8042804b3c2c360835d07060c2c0b18ed2802f008c0a6812d07ca009401481b7036222a4047906d009e17cc0a98f7700f2107c00b8076805300942b2810100e607140ba8781004a07e4011814d025a0f940e9802905f20e6c07a86c903d621a207ac073038a05d40b686f700ed00a609c810100e607140ba816d1ff204b401281f903a60bac3cf810702b20a3419a810300e607140ba83e5025a1d8469f81f90a7200a410082050046053409683e503a60e7c2c783c300b603d2083c1610b22057429c8f2d0b1d04063c083e5025a34fc01281f90402074c165839b0546023c09c906d020e0d840b0810102ba14ec29a84a2820f0a8c14a829102fe05648c7874d0207403c03b408f8aca00960fc8201040a008c0a6812d07ca074c16c85670896023c3b087810382040c0ac8025052a07840d781691b3237bc0bd8dfe804b34fc2b380731ff207140d38175095e1b2436a869d0d3e1e7c14b8917004a041a047c1b70e6e023c0d88567034e013c366408f825a06c40db856708e6023c0b041c18f02080408182050046053409680b703c206bc0b48df0835f0f9409681af06660e145d783351272013c2f941af860a1d820d3c47702ba04e20cbc527015d061622f84551cf50606335817d87920af43de87bf1d52017a033c1cd1b82019a02fc5c10792017c65f417b8506190c0d34169827a05bc0c281ac82a71a7c133862e829f20d419841199122149a07ac4870c9a2472074c50500ed03465478078816f141c05b40c5874e0fcc3df8767086e3f2205ac54504710126024807681370804114405d87520ecc097404d809a05ac1d3810a809b0e8c1d68110808f3a8c01cc52701a900161df81d1060a0f8c80e855305ae0d7431580050c9e01cc138821b0661007606890088023399435a8e66801f321486040038e3e081400182c3001e00440ec814d03b6197c38d8155044e34b2008c26707be3e3c0a7817d00ed003e103813c8007001400783fb0005003e1ef90a0800700140018076800b0bac16b4003808e003c0728003023200141ef86f300220bcc2508267003a08f415585dd0e361a9a00ec4a1040a1a141038005009a057c01d8039012a00fc32986c10246403c02e871b03fa007431b8a6b018a433c05a401d829a389435d801c809b09e40914011808e003c0728119040a1a14103800502ae054c178835f034205a4147804d056212d4052841d07760e4416f80e901ea004404d8286809b0a3c32986c11f320b7c02681c701e905a614a8fa88233081434283df054623340b186f31da60b34162870708120eec08281db108a0552023c04706160084027c05100ed011e02782050d0a0f7c103800506b60d7417581a1032e0e7c37885ef0023065461f8168800b00141db863d0a6e011c1758010808f081431e8aef06b20f7c26d843b008e0462008c25904ca0c141988d4f002103361ef824a815302a406383d5015502a61e583c7015102460c580cd129a0702038c18b03020d940e0402d8b121a3476d4023849a04a42d2802d078e008c8ea81d8805b01c40eb402380ee08140c88201027a16940e683a901de01c40eb80af078e1eb4499868f1d361e3c3de87bf02aa194c32a865b0f361d9c47b84390e2a00b40d7816f219e1b6418e817b012206b43d881050aca0a7417180230426056a0d7c07103ae06bc1de90b502b60b4c0918299048e0b02048c21103421d9c21c8715005a1e9c0e690cf063a06b43d88091053a1d6c0ad407180e208da06dc16f06d6048a038c12d00e2075412080db03b10906038815b03aa09340b7812d042206841f2889d048a076415182ca83ab01c4126812d0422068410083e50cbe094412b81d502160f140fa82411139095e2d291d5078a056a128c24d0cbe0ea409485a51d8e0bf48ea887302f20de43cb90eb066904a6100813c80e3080409e812d042206c4094824d062201c403b80e500a2169434283a903b2197c75784d506ae008a038c12d042206c40948163004609440b0809500e109462818076849b08140c842418532091416542398d1a439461f8845130e21f210ac191042a075a0c6d01300ed061e10f820a822f044c06a8187031a031c08b819283bb11547db415d82ba1d6421a87b280df0ea4037415d8eb2057422d844d1b7905766dc84551d09045e0ae818a807b045c089811b01ea00f406941c782f20bf20cfc3cb21d9008e0578237027213840948311200e1a1419d87030046159c2958201033e071c7298e591cae38ec31886cb0dda2174429858d064637cc29d815f013d071e2168164833f13847288e631cc2396c0cf842d085e1b2c31a83b50b4a07740e386551d5d008e4aa802304023e1c052815302ae37d47288da51c7a39842fc8e5a81b708441f486f103a60a8c7608baf1d9e036c3b04237840a1ac439042358d1602ba119c4e1015d067e071842d033d04260848ec6845f22643b4422d829a2b5c09e4119876e0c1419840e981d2197c08c42298012033a00dc3e11f0e006c5ba411d83ae04740ed4221801205ba10fc3bf0c81086e11888ce80e301c403b401784fe005a047c0e500ed017602e808e842b1f4c05740c38092030a106c71902a9001e00387d68413001c2ea41fd800e14f20f9c0070bcd07c60038b3a83d3) (ReplayFast.packedGroup 6 0x172c672800100c2018c2a487ab1c12386c713848902e602047d783c1058e0d541cf81fb0385013e13b91fb1c4901362b1803e808700fc71284731b36387414b828b024500fe01f80430526367409140439c4a00fc6cd804f1e2e388201fce25007e0134711403f9c4a00fc70f80431c423c5c029403f80ee00fc04384a91c4e0b440ec805300d20274282865f0299014e0e4829102450136029804d1c3e388401f806b01423c5c148406d8f9a01b203ac22303b1019e033812280b7016c7284039807202aa038c9011a52069a037c1a90a4e0372036c44b1ecd019e03f813880a7116409c404f88ae04e2026c4530271010e227813880773c8c038403788a6013a006c38b001900d60af80a6803b0f84115401b878a07d2006c8a90ec100162b08027001a033c0268719029a344434283e9000a1c6c107801b04223e1c00b83f50f7e1f0c7568757109200d427486bd006e033c00e8f970076338a01bc0e116fa078a00ec035041e053400e83c10cbe00da00ec653029a033c274820f03ca15e42d5850d03c600746f2825d0a46043c47d81d680371c6c006820f009a0fa46888027000a07dc0298043002e0d7c060835d003624940d14043809a0414013800d019e1c640a6800507ea1efc756803509d2010c39d405f89a615bc26740438e3200342b185590272143c02140538b8a15dc2ae85630ab101363c3800d8e36064402481db0792001409f804900a62dc40a6800d00be1e94036871b009a07a4033807b0245019e1e487bd0f7e085c756878500de038c15e806680df05f42b080fa80db06540c180ad0302042a02fc71b000a0034026805316e20534024813f0322005c0f480bb07e21ef410b81db015e05f409e400d80a620145b886a3000a1c6c02f8561032200340618678801b005c0b781d9035a056c36e800c80bf1c6c0c880530f4a2dc40a680050ac604e409186371c7e0dac0b740538092076c0eb8027000a1eb43e987bf1d5a158401a404180820532024c023007b1c640a640278e360642002c229004e171438b8381000a2da2013c04900a61c640a68023027e0014013803d04120ea41f987bf1d5a1ef475487bf075208240a681e900da031410b8ec70266017c09a403d843e01da013c719029a008c0298049041200142e2871b0e4e09bc0f08e2b07520fbc3df8ead081a008c0eb803d048e009a01ec023007a087c079404980a61c640a680050e36158c40280490272158434281d900de008c03a8187036901d62ce823301f9014e38c814d0e36014c2b188050092035409c85610d0a04bc02e84e10356197c2ce8eae80a71c6c0638005029a008c0c981cf07a6014c08883bf043e062c08b807501d6119a03ac12f00ba200414d886b120a37843d840538e360534011805280db032c0ce87d301c500162b18004804f035c3e9819a800b1c640a68005004608a2002c22900da201401382eb05e21c6c38c8f170b8a15840a6813900ea06f4250903d000a3fcc302809e80eb01d4231825b1e2215742c2852502e2008406c8918804f01b44028c570bc61c6c38c814d02721234013807583c238fc31b812280db1c640a6871b0452008c1058719029a01dc11480230272171437881d1000a0efc2b081890b5603b403e8083071601b42228075029e027a03ac5ab03a23c5c03a843f0aa2315c241808518de367c1a0811480db0c942c2806d011601ac0b0408b8b0a157442691b7106a069a041c077045203b40c78561077e1c640e885c50e2e14a42138083096a1ddc24f8b60810714a407685ab0272315c222809f0c5244c425c808480fb03b42d5818f03a204e43788601090a0c9422281571f6a0e3438b8529200e109c04f406d80da0bea03cc2a307720f6c1cf407389c604e2008cf9100223e4435b86b91cd900760a0801d1b2e370a038cff91ff60bca02dc42d0271014610380ce809f039c0f987f7000203fa022c0150451010e0ee81851cf100760a281431b2500561f2812d004605341028201002a3e1c8a781b9036601dc28280e50bb6058402189a1003a479401f8baf070a0e4c19981e10ac205a46fe8dc51bf637e430f8dd08087141c05b8161012a15ea00ac023029a03a400a40298322055403e813c804b036c0c8401782b60d940b7401587ca04b4011814d040a005c0ff8025002a00a412d804f0afe3fe4022815901262a3c40780a7013204e402880d10086022c360901300e602bc0ec815109ae01c2028c5810afe1b5418787fe808b2a3c0b081a7052e01143078079061e177c0b18242809f00a400a825b0046053400b802507ca04b40ff85af0b0215fc1088201040a013c17586c100a2016c36a807381a2425c63782310132052c308405b88c6185c18480bd01a205646374051809a06440aa8007033d013e17c83930afe1b54021ca8f008601da00ac077004a00a41f2812d00460534100801502c2005c7fc81a7009e1a1410281e103fe16bc108805b00ba06446158154809f0114785911522561b2200ac02307ca04b400b81ff0afe053489c8069227a1a7c1c982a30d92194c041801502ee05e417e81288053008c1f2812d002e07fc0a6877f0d8200a40ac818c8053367c14a8122804b005c09680cd07ca04b400b826503fe15fc100903d004a02944308077002b014400a8020804b005c81e83e5025a008c0a6826704ca))) (q (q (ReplayFast.packedGroup 6 0x3c000813d076a08140098015022a046c08980f91d6e1ef4751852701a5006e00580cf040204f4011814d040a005438c80a90322075c0aa816f110a065a005c00b003a076c007801302aa056c09f8191003608a40b7811f026100763ee800b8e3e02bc00581db029a007409d8154803b1c6c00f400b803e0024101822106261584005401783ce07c40c9400f8026003c2b08009002e007400a8f3d019e08a40008025027a07640648028803b02bc0c8801703b2075c4eb8154802f1c840078017019e01dc1778f050a0a169c33a80ef0fca189480187010be604da00bc721027e01dc107867500020f0407b801c801f004c00787210406003c0a68023027a074c38d800903760d7c00b822902d2033c7378ad70e2a06d40958765011a3a8c013400f801e00cc005400f801e006c00a8035006604f41f0803710f606dc0fb8f3f1202217c010815f0022194c696886b1d4602bc015800c804300840188566804300840d384af002100de1f0825e806b0f84826801b060a3e7401981bb0362118c0928199212e159c0188099139a02dc13080e508523c240d340338406080400d402d87e21ef47518155015e00ae29381d6804f01bc0d2401b845205bc0c881ad0026055436e86b28003026c10080770056006c7d48001004e048a015c0770406064400981550e42225c0eb8119015d009e03a816e8037033c01380a300ce00ac03b82030322048c0b780af00260dac0aa83cb0036181c0eb81ad112e08ec0ec82231b3500ae2878027840600c400fc0130e41004636480110299006e1d4827c803308944e3400b827a002c0d640178452002e867816e8013002c0ad800903b202bc0b2871f029a197c00b81db0032033c103813d0c1a34b200cc1db03b2053432f83b31d3e003200bc65f0406008c09e88e5019d003e1028228801702bc00583b7060a08a41038003040a04f40eb81db0bd624fa005c00d02de02bc00481d900162204424800f03ae000c067871f029a197c3458cac801f0f543ea80cf040e015409e400b801205bc0ec80770016048c1118001047606b436e8001205239146d5828b1cd1002e057852703ae43cc38f800e80130ee4057816500ee004c0aa8009040e03bc09e81cd076a002c0ad800303ae149c1ea887d1d463ab4696865305a60a64396840320aa05ba005c077040e04f40aa858910fa3ab469686530112075c1ca820503b500260678009015e004c0aa8019040604f42d280cf00ee05bc1d7871f029a003c34584e90016005c01986531d5d005e057815503ae043c5b2824506bd002e067801302ca05540b7871f015e053427483af0032080c09e85a502ce056c0038dcf001621f443f86db0db23ab43d48d2d0caa47b40eb801701e20954016824f09ba43fa00cc0cf03b604ec38f814c802f1a5c08785bb0fe201ca007c165015e005c0a68019001e080c09e80cf09d2006c0aa868b003e3b640ec401f829a0064007801700360f740e983b903ee09247c784431ffa30ca00dc1d30de2006c10180cf045a076200bc14d03ae1a3c00c80cf021e003c101813d09d2059c2dc8077076a169475786530caa005c0aa8e2f024e0f5400f8b65047e21f4440829d08f2186c3b38ead0e723ae402f8433045205bc3c285d9035a2d0c0ef915a802f053406784e903ae043c00b400f829a033c0d081db021a003a00cc1a10046070c00c81da801f003c006401b849201e200cc00d0006047400740138e0600360068155006a076400981db03ae006406783b3004d006638d81d703b6064400c816f0e320534020875e8033075c0ed800502ca16f401e813f07a6059c03b80b9003204f2009c1d903b601dc01b8719029a1c6c0c883c9062a04f400980198ca200640d6401383b201dc38c814d0792197c1f3800502ca05bc009815b0f4a048c015836b0476181c0d6401387920c041b2801b043a0a6400987bc806f1c6c06781db0322037c057403582aa003401b8787006a01dc0ed8167027e030c38d813d03220604057403583b61c6c10a4027800a05942de87e9004d00360aa8043002a00fc00280af006e033c274871b002e0414108820f001a1eea00bc0430e32005438d804502de00fc0c880af000a0d2415183e9009200d40ad801700760f1430381ad0aca143c02d4049802a033c38d804502de0644091836b07ea1cec3df80671d5a1e142b281ac80871c6403b8049019e02bc0eb810f000a05942dc814d09d21a3c38d819100121eb41e3856902de1ef43e1878f12663c043ab86530dba13440a48b0b035900fe0ec87190092033c114816f029a197c38d81911a221a1401f86bd09d202ba01fc14d0cbe0eac423884f0f2a3ab439e8f6907e60fd41908146806f08340a6403590aa096447382188057088c000402183da058406740019c4a00fc00084751b3611bc70f84691c42015c010802b0bf60dbc03b8743091201b2018c50100ed008601f800108ea0082000c03f000238842368031052e048a018c03f0002388423680219b3620ec71240018086387c711842b034e013409080010042072c6e340218002389424980211eaa3eec71484bd006d008671280310c46386c71285fb09f200d4067400180ca389430c85fb007e09dc04c8097009e20bc41687cd0d5a21bc6e380b1004200044218e2922c6249416c82531c3500064378dc704ee) (ReplayFast.packedGroup 4 0x5542df8155001e005c3de87bf1d463ab4387870d0d0a001c00886530dfe16742b081ac802f0004059401583c2005405782451c7a016425e84bf1c863d546ec4015832207841d4800f00020fb43de81db1d520ea4000802f02aa02bc41c811c80270004105400f802e000600580cf040a064400580cf040a003c00c81e1040204f42d283b500260054054801b004a38b41f887bf0ece1c540bc84030016033c00a8019040a02fc329800f03c2006c011814d01d2000419a8e3d0e9e125403884b501210066009801b02aa008400c84490039006600580cf00260554010801b040204f432980190039008600580cf00460534100813d040a004c07480210d92194c8ef80268043002c067801b040a003c00a8685004207bc09740218016033c1028013004e002c0678205002a031c14d800f037e00a4100813d076a073400980a9004100a600580cf0046053400d800f040204f41da81cd0026005410280a901d20094329844900221a1401480c7037e009c097887d11020a6c3ce872d224a391a014c00b019e080409e8013002a081405483b50059009600580cf040204f40098015040a0092013c00b019e005401c80c6804b02a4696804b10d6031c02380aa804321f4440872d0f3a0cf200ec00b019e00540eb80af13ae0762000c00b019e)) (q (ReplayFast.packedGroup 2 0x194c11a8704800b01dc00580cf000a001c1578089001e0534000800b02ce076c006823903ad003e38f87190322003c0aa401180160142007c00103b6003c0eb836d015d003e007822f000d003e00081da800f02bc00580cf000e03a43904007802a002c067800707520ebc02e83b502d6098c09e40078322) (q (ReplayFast.packedGroup 1 0x16940098003016a075a002c005001a00243818006800b04f4006815b002a00140ec4015801e053408480ae800b16941da800d0002076c007814d000a) (ReplayFast.packedGroup 0 0x1e007c0088005027a003c0a680010016033c0b381db001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30980 : (runProg 6 (evenMask 217) (s30980,get4 s30980 0) p30980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h62 h64 h76 h80 h88 h103 h108 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z805 80),(R (R Z4925 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7243 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3884,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z998,(R (R Z5003 u12 12) u76 76),Z998,Z998⟩,⟨Z1894,Z6066,Z1894,Z1894⟩,⟨(R Z2785 u126 126),(R Z7708 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z298,Z4278,Z298,Z298⟩,⟨(R u29 Z1255 29),Z5195,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2068,(R Z6426 u116 116),Z2068,Z2068⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z476,(R Z4760 u103 103),Z476,Z476⟩,⟨(R u93 Z1484 93),Z5431,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R (R Z6664 u116 116) u122 122),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R (R Z4943 u12 12) u76 76),Z883,Z883⟩,⟨Z1759,(R Z5779 u112 112),Z1759,Z1759⟩,⟨(R u49 Z2588 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z191 u76 76),Z4036,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1065,(R (R (R Z5024 u12 12) u76 76) u112 112),Z1065,Z1065⟩,⟨Z1956,Z6152,Z1956,Z1956⟩,Z2822⟩,⟨⟨Z322,Z4388,Z322,Z322⟩,⟨Z1322,(R Z5272 u112 112),Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R (R Z6470 u24 24) u88 88) u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 (R (R Z3314 u112 112) u126 126) 128)⟩,⟨⟨Z512,Z4816,Z512,Z512⟩,⟨Z1500,Z5493,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6819 u24 24) u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z933,(R (R Z4962 u12 12) u76 76),Z933,Z933⟩,⟨(R Z1812 u103 103),(R (R Z5831 u103 103) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2653 u60 60),(R (R (R Z7638 u24 24) u88 88) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z249,(R (R Z4080 u12 12) u76 76),Z249,Z249⟩,⟨(R Z1119 u24 24),(R (R Z5053 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1987,Z6242,Z1987,Z1987⟩,(R u128 Z2868 128)⟩,⟨⟨Z354,Z4596,Z354,Z354⟩,⟨Z1368,(R Z5322 u112 112),Z1368,Z1368⟩,⟨Z2189,(R Z6520 u92 92),Z2189,Z2189⟩,Z3351⟩,⟨⟨(R Z560 u76 76),(R Z4863 u112 112),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),(R Z5554 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),(R (R Z6889 u24 24) u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z971,(R (R Z4982 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1840 u44 44),Z6000,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2750,(R (R (R Z7664 u24 24) u88 88) u122 122),Z2750,Z2750⟩⟩,⟨⟨Z282,(R (R Z4119 u12 12) u76 76),Z282,Z282⟩,⟨(R Z1170 u24 24),Z5137,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2036,(R Z6288 u123 123),Z2036,Z2036⟩,Z3011⟩,⟨⟨(R Z402 u88 88),(R (R Z4734 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z5374 u103 103),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6578 u116 116),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3427⟩,⟨⟨(R u80 Z708 80),(R (R Z4907 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z5613,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R (R Z4929 u12 12) u76 76) u103 103),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5733 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3946,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1005,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1005,Z1005⟩,⟨Z1924,(R Z6080 u116 116),Z1924,Z1924⟩,⟨Z2794,(R Z7746 u123 123),Z2794,Z2794⟩⟩,⟨⟨Z307,Z4300,Z307,Z307⟩,⟨(R u93 Z1287 93),(R Z5217 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6440 u122 122),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z491,Z4771,Z491,Z491⟩,⟨(R u93 Z1488 93),(R Z5438 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6680 u122 122),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R (R Z4948 u12 12) u76 76),Z920,Z920⟩,⟨Z1763,(R Z5790 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4056 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1963,Z6180,Z1963,Z1963⟩,(R Z2836 u103 103)⟩,⟨⟨Z331,Z4428,Z331,Z331⟩,⟨Z1329,(R Z5286 u103 103),Z1329,Z1329⟩,⟨Z2133,(R (R Z6478 u24 24) u88 88),Z2133,Z2133⟩,Z3320⟩,⟨⟨Z530,Z4834,Z530,Z530⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5510,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2362 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z942,(R (R Z4968 u12 12) u76 76),Z942,Z942⟩,⟨(R Z1817 u103 103),(R Z5865 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7643 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z261,(R (R (R Z4089 u12 12) u76 76) u103 103),Z261,Z261⟩,⟨Z1139,Z5073,Z1139,Z1139⟩,⟨Z1996,(R Z6252 u92 92),Z1996,Z1996⟩,(R (R Z2889 u88 88) u116 116)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4624 u103 103),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1375,Z5340,Z1375,Z1375⟩,⟨Z2206,Z6536,Z2206,Z2206⟩,Z3372⟩,⟨⟨Z564,Z4869,Z564,Z564⟩,⟨(R u29 Z1556 29),(R Z5562 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z981,(R (R (R Z4986 u12 12) u76 76) u112 112),Z981,Z981⟩,⟨(R u108 Z1849 108),(R Z6020 u122 122),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2757,(R (R (R (R Z7675 u24 24) u88 88) u116 116) u122 122),Z2757,Z2757⟩⟩,⟨⟨Z286,Z4156,Z286,Z286⟩,⟨Z1186,(R Z5160 u112 112),Z1186,Z1186⟩,⟨Z2040,(R Z6360 u92 92),Z2040,Z2040⟩,Z3018⟩,⟨⟨(R u1 Z415 1),(R (R Z4738 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1418,Z5381,Z1418,Z1418⟩,⟨(R u45 Z2297 45),(R Z6592 u122 122),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3455⟩,⟨⟨Z741,(R (R Z4911 u12 12) u76 76),Z741,Z741⟩,⟨(R u93 Z1595 93),(R Z5646 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),Z7148,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4933 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5753 u103 103),Z1735,Z1735⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R Z7335 u24 24) u88 88),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩⟩,⟨⟨Z177,Z3984,Z177,Z177⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z5013 u12 12) u76 76) u103 103),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1936,Z6114,Z1936,Z1936⟩,Z2801⟩,⟨⟨Z314,Z4336,Z314,Z314⟩,⟨Z1304,Z5241,Z1304,Z1304⟩,⟨(R Z2082 u112 112),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R Z3237 u61 61)⟩,⟨⟨Z503,Z4777,Z503,Z503⟩,⟨(R u93 Z1492 93),Z5457,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R (R Z6719 u24 24) u88 88),Z2329,Z2329⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R (R Z4954 u12 12) u76 76),Z924,Z924⟩,⟨Z1782,(R Z5797 u112 112),Z1782,Z1782⟩,⟨Z2634,(R (R Z7570 u24 24) u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4065 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,(R (R (R Z5037 u12 12) u76 76) u112 112),Z1101,Z1101⟩,⟨Z1971,Z6200,Z1971,Z1971⟩,Z2840⟩,⟨⟨Z343,Z4488,Z343,Z343⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z5293 u112 112),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨Z2156,(R (R (R Z6486 u24 24) u88 88) u123 123),Z2156,Z2156⟩,Z3326⟩,⟨⟨Z550,(R Z4844 u112 112),Z550,Z550⟩,⟨(R u29 Z1508 29),Z5531,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R Z6831 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z955,(R (R Z4972 u12 12) u76 76),Z955,Z955⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨Z2731,(R (R Z7652 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z265,(R (R Z4100 u12 12) u76 76),Z265,Z265⟩,⟨(R Z1144 u88 88),Z5096,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,Z6262,Z2001,Z2001⟩,(R u49 Z2907 49)⟩,⟨⟨Z383,(R Z4648 u103 103),Z383,Z383⟩,⟨Z1382,(R Z5347 u112 112),Z1382,Z1382⟩,⟨(R u108 Z2217 108),(R Z6548 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4879 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5580 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7042 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,(R (R Z4993 u12 12) u76 76),Z985,Z985⟩,⟨Z1857,Z6038,Z1857,Z1857⟩,⟨Z2772,(R (R (R Z7680 u24 24) u88 88) u123 123),Z2772,Z2772⟩⟩,⟨⟨Z290,Z4216,Z290,Z290⟩,⟨Z1193,(R Z5173 u112 112),Z1193,Z1193⟩,⟨Z2045,(R Z6392 u122 122),Z2045,Z2045⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z441 65),(R (R Z4742 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5391 u103 103),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2305 45),(R Z6606 u116 116),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3462⟩,⟨⟨(R Z747 u16 16),(R (R Z4915 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5666,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4939 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1755,(R Z5767 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R (R (R Z7341 u24 24) u88 88) u123 123),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z186,Z4016,Z186,Z186⟩,⟨Z1042,(R (R Z5020 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1945,Z6132,Z1945,Z1945⟩,Z2809⟩,⟨⟨Z318,(R Z4350 u112 112),Z318,Z318⟩,⟨Z1315,(R Z5260 u103 103),Z1315,Z1315⟩,⟨(R u45 Z2096 45),(R (R Z6458 u24 24) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R Z507 u76 76),(R Z4794 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5482 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z6753 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,(R (R (R Z4958 u12 12) u76 76) u103 103),Z929,Z929⟩,⟨Z1789,(R (R Z5823 u103 103) u112 112),Z1789,Z1789⟩,⟨(R Z2649 u60 60),(R (R (R Z7633 u24 24) u88 88) u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4073 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z5043 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1975,Z6220,Z1975,Z1975⟩,Z2852⟩,⟨⟨(R Z350 u103 103),(R Z4536 u112 112),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z5303 u112 112),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u108 Z2173 108),(R Z6504 u92 92),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3335⟩,⟨⟨Z556,Z4852,Z556,Z556⟩,⟨(R u93 Z1528 93),(R Z5537 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R Z6842 u116 116),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3849,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z967,(R (R Z4978 u12 12) u76 76),Z967,Z967⟩,⟨Z1830,(R (R Z5984 u24 24) u88 88),Z1830,Z1830⟩,⟨(R u62 Z2743 62),(R (R (R Z7658 u24 24) u88 88) u123 123),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z275,(R (R Z4105 u12 12) u76 76),Z275,Z275⟩,⟨Z1148,(R Z5122 u112 112),Z1148,Z1148⟩,⟨Z2032,Z6276,Z2032,Z2032⟩,(R u62 Z2953 62)⟩,⟨⟨(R u80 Z390 80),Z4680,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1407 u92 92),Z5356,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u108 Z2224 108),(R Z6562 u123 123),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3397⟩,⟨⟨Z671,(R Z4897 u112 112),Z671,Z671⟩,⟨(R u93 Z1580 93),(R Z5600 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3645⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z991,(R (R (R Z4997 u12 12) u76 76) u112 112),Z991,Z991⟩,⟨Z1871,(R (R Z6056 u24 24) u88 88),Z1871,Z1871⟩,⟨(R Z2781 u126 126),(R Z7697 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z294,Z4256,Z294,Z294⟩,⟨(R Z1198 u88 88),(R Z5183 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,Z6412,Z2049,Z2049⟩,(R u62 Z3176 62)⟩,⟨⟨Z459,(R (R (R Z4746 u12 12) u76 76) u112 112),Z459,Z459⟩,⟨(R u29 Z1474 29),(R Z5411 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),(R Z6622 u123 123),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3488⟩,⟨⟨(R u80 Z757 80),(R (R Z4921 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5698 u112 112),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2524 49),(R Z7238 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z806 80),(R (R Z4926 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5727 u103 103) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7266 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3885,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z999,(R (R (R Z5004 u12 12) u76 76) u103 103),Z999,Z999⟩,⟨(R u109 Z1905 109),Z6070,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),Z7733,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z299,Z4280,Z299,Z299⟩,⟨Z1278,Z5198,Z1278,Z1278⟩,⟨Z2069,(R Z6428 u116 116),Z2069,Z2069⟩,Z3211⟩,⟨⟨Z477,(R Z4763 u112 112),Z477,Z477⟩,⟨(R u93 Z1485 93),Z5433,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R (R Z6666 u116 116) u123 123),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨Z894,(R (R (R Z4944 u12 12) u76 76) u103 103),Z894,Z894⟩,⟨Z1760,(R Z5782 u112 112),Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4051 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u93 Z1070 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,Z6156,Z1957,Z1957⟩,Z2828⟩,⟨⟨Z323,(R Z4392 u103 103),Z323,Z323⟩,⟨Z1323,(R Z5277 u103 103),Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R (R Z6472 u24 24) u88 88) u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3317⟩,⟨⟨Z524,Z4826,Z524,Z524⟩,⟨(R u29 Z1501 29),Z5495,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R (R Z4965 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1813 u103 103),(R Z5843 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2654 u60 60),(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z255,(R (R Z4084 u12 12) u76 76),Z255,Z255⟩,⟨(R Z1121 u24 24),Z5061,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1990,Z6244,Z1990,Z1990⟩,Z2869⟩,⟨⟨Z357,Z4600,Z357,Z357⟩,⟨Z1369,Z5327,Z1369,Z1369⟩,⟨Z2203,(R (R Z6524 u92 92) u122 122),Z2203,Z2203⟩,Z3352⟩,⟨⟨(R Z561 u76 76),Z4864,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1552 u126 126),Z5558,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2398 45),(R Z6890 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3857,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z972,(R (R (R Z4983 u12 12) u76 76) u103 103),Z972,Z972⟩,⟨Z1845,(R Z6008 u116 116),Z1845,Z1845⟩,⟨(R u62 Z2751 62),(R (R (R Z7665 u24 24) u88 88) u123 123),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z283,(R (R Z4120 u12 12) u76 76),Z283,Z283⟩,⟨(R Z1171 u24 24),(R Z5143 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2037,Z6350,Z2037,Z2037⟩,Z3015⟩,⟨⟨Z406,(R (R Z4735 u12 12) u76 76),Z406,Z406⟩,⟨(R Z1412 u123 123),Z5376,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6580 u116 116),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3430⟩,⟨⟨(R u80 Z710 80),(R (R Z4908 u12 12) u76 76),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1592 93),(R Z5620 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7116 u24 24) u88 88) u123 123),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R Z4930 u12 12) u76 76),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5734,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z167 u12 12),(R (R Z3975 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1009,(R (R Z5008 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1925,Z6088,Z1925,Z1925⟩,⟨Z2795,(R Z7770 u116 116),Z2795,Z2795⟩⟩,⟨⟨Z308,Z4312,Z308,Z308⟩,⟨(R u93 Z1292 93),Z5225,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6442 u123 123),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z492,Z4774,Z492,Z492⟩,⟨(R u93 Z1489 93),Z5442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6692 u122 122),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R (R Z4951 u12 12) u76 76),Z921,Z921⟩,⟨Z1765,(R (R Z5791 u103 103) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4058 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z6184,Z1966,Z1966⟩,(R Z2837 u103 103)⟩,⟨⟨Z332,Z4444,Z332,Z332⟩,⟨Z1341,(R (R Z5287 u103 103) u112 112),Z1341,Z1341⟩,⟨Z2136,(R (R Z6480 u24 24) u88 88),Z2136,Z2136⟩,Z3321⟩,⟨⟨Z531,Z4840,Z531,Z531⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z6826 u24 24) u88 88) u122 122),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R (R Z4969 u12 12) u76 76),Z943,Z943⟩,⟨Z1818,(R Z5910 u92 92),Z1818,Z1818⟩,⟨(R u113 Z2714 113),(R (R Z7644 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z262,(R (R (R Z4091 u12 12) u76 76) u103 103),Z262,Z262⟩,⟨Z1140,(R Z5080 u103 103),Z1140,Z1140⟩,⟨Z1998,Z6256,Z1998,Z1998⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4628 u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1376,Z5341,Z1376,Z1376⟩,⟨Z2209,Z6538,Z2209,Z2209⟩,Z3373⟩,⟨⟨Z618,Z4872,Z618,Z618⟩,⟨(R u29 Z1557 29),(R Z5565 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6974 u24 24) u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,(R (R Z4987 u12 12) u76 76),Z982,Z982⟩,⟨Z1851,(R Z6024 u123 123),Z1851,Z1851⟩,⟨Z2763,(R (R (R (R Z7676 u24 24) u88 88) u116 116) u123 123),Z2763,Z2763⟩⟩,⟨⟨Z287,(R Z4170 u112 112),Z287,Z287⟩,⟨Z1187,(R Z5166 u103 103),Z1187,Z1187⟩,⟨Z2041,Z6362,Z2041,Z2041⟩,(R Z3020 u60 60)⟩,⟨⟨(R u1 Z421 1),(R (R Z4739 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,Z5383,Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R Z6594 u123 123),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3456⟩,⟨⟨Z742,(R (R Z4912 u12 12) u76 76),Z742,Z742⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4936 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5757,Z1736,Z1736⟩,⟨Z2575,(R (R (R Z7337 u24 24) u88 88) u116 116),Z2575,Z2575⟩⟩,⟨⟨Z179,Z3986,Z179,Z179⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R Z5014 u12 12) u76 76),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1937,Z6118,Z1937,Z1937⟩,Z2804⟩,⟨⟨Z315,(R Z4338 u103 103),Z315,Z315⟩,⟨Z1307,(R Z5242 u112 112),Z1307,Z1307⟩,⟨Z2083,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2083,Z2083⟩,(R u128 Z3245 128)⟩,⟨⟨Z504,Z4783,Z504,Z504⟩,⟨(R u93 Z1493 93),(R Z5459 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6720 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z4955 u12 12) u76 76),Z926,Z926⟩,⟨Z1783,(R Z5802 u112 112),Z1783,Z1783⟩,⟨Z2635,(R (R (R Z7572 u24 24) u88 88) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4068 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1102,(R (R Z5038 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1972,Z6204,Z1972,Z1972⟩,Z2841⟩,⟨⟨Z347,(R Z4496 u112 112),Z347,Z347⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z5298 u112 112),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R Z2159 u44 44),(R (R (R Z6488 u24 24) u88 88) u123 123),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3327⟩,⟨⟨Z551,Z4849,Z551,Z551⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5532,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2384 45),(R (R Z6833 u92 92) u116 116),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z959,(R (R Z4973 u12 12) u76 76),Z959,Z959⟩,⟨Z1824,Z5968,Z1824,Z1824⟩,⟨Z2734,(R (R (R Z7654 u24 24) u88 88) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z267,(R (R (R Z4101 u12 12) u76 76) u112 112),Z267,Z267⟩,⟨(R Z1145 u88 88),(R Z5110 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2002,Z6264,Z2002,Z2002⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 Z384 80),(R Z4656 u112 112),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1386,Z5348,Z1386,Z1386⟩,⟨(R u108 Z2219 108),Z6552,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3388⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4882 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5592,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7056 u24 24) u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R (R (R Z4994 u12 12) u76 76) u103 103),Z986,Z986⟩,⟨(R u108 Z1859 108),Z6046,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2773,(R Z7688 u92 92),Z2773,Z2773⟩⟩,⟨⟨Z291,(R Z4224 u103 103),Z291,Z291⟩,⟨(R Z1195 u88 88),Z5177,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,(R (R Z6402 u24 24) u88 88),Z2046,Z2046⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4743 u12 12) u76 76) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R (R Z5392 u103 103) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6608 u116 116),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3464⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4916 u12 12) u76 76) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5675 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7229 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4940 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z5769 u112 112),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4020 u103 103),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u29 Z1044 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6136,Z1948,Z1948⟩,Z2810⟩,⟨⟨Z319,Z4356,Z319,Z319⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2107,(R (R Z6460 u24 24) u88 88),Z2107,Z2107⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R Z508 u76 76),Z4798,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5483 u103 103) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,(R (R Z4959 u12 12) u76 76),Z930,Z930⟩,⟨Z1799,(R Z5824 u103 103),Z1799,Z1799⟩,⟨(R Z2650 u60 60),(R (R (R Z7634 u24 24) u88 88) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4076 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1116 u24 24),(R (R Z5046 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1976,(R Z6224 u122 122),Z1976,Z1976⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z351 u103 103),Z4556,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1360,(R Z5306 u112 112),Z1360,Z1360⟩,⟨(R u108 Z2177 108),(R (R Z6512 u92 92) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3337⟩,⟨⟨Z557,Z4855,Z557,Z557⟩,⟨(R u93 Z1529 93),Z5541,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z6848,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3850,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z968,(R (R Z4979 u12 12) u76 76),Z968,Z968⟩,⟨Z1831,(R Z5988 u92 92),Z1831,Z1831⟩,⟨(R u62 Z2745 62),(R (R (R Z7661 u24 24) u88 88) u116 116),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z276,(R (R Z4107 u12 12) u76 76),Z276,Z276⟩,⟨Z1164,Z5123,Z1164,Z1164⟩,⟨Z2033,Z6278,Z2033,Z2033⟩,(R u62 Z2964 62)⟩,⟨⟨Z392,(R Z4693 u112 112),Z392,Z392⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5358 u112 112),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨Z2233,(R Z6564 u123 123),Z2233,Z2233⟩,Z3399⟩,⟨⟨(R Z694 u16 16),(R (R Z4904 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5603 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z992,(R (R Z4998 u12 12) u76 76),Z992,Z992⟩,⟨(R u45 Z1873 45),(R Z6058 u92 92),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u126 126),(R (R Z7699 u92 92) u116 116),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z295,Z4265,Z295,Z295⟩,⟨(R Z1199 u88 88),(R Z5186 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z465,(R (R Z4747 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1475 29),Z5414,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2316 109),(R Z6624 u123 123),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3489⟩,⟨⟨(R u80 Z758 80),(R (R Z4922 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5701 u112 112),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2525 49),(R Z7239 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 Z811 80),(R (R Z4927 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5728 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z7268,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z164,Z3886,Z164,Z164⟩,⟨Z1003,(R (R Z5005 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u109 Z1906 109),Z6072,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7735 u116 116),Z2787,Z2787⟩⟩,⟨⟨Z300,Z4288,Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z5203 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2072,Z6432,Z2072,Z2072⟩,Z3228⟩,⟨⟨Z478,Z4764,Z478,Z478⟩,⟨(R u93 Z1486 93),(R Z5435 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R (R Z6668 u116 116) u123 123),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z906,(R (R Z4945 u12 12) u76 76),Z906,Z906⟩,⟨Z1761,Z5785,Z1761,Z1761⟩,⟨(R u49 Z2590 49),(R (R (R Z7506 u24 24) u88 88) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4052 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1076 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1961,(R Z6160 u122 122),Z1961,Z1961⟩,Z2831⟩,⟨⟨Z328,Z4396,Z328,Z328⟩,⟨Z1324,Z5279,Z1324,Z1324⟩,⟨(R u109 Z2122 109),(R (R Z6474 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3318⟩,⟨⟨Z525,Z4827,Z525,Z525⟩,⟨(R u29 Z1502 29),(R Z5499 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6821 u24 24) u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z4966 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1814 u103 103),(R Z5846 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R (R Z7640 u24 24) u88 88) u92 92) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z256,(R (R Z4085 u12 12) u76 76),Z256,Z256⟩,⟨Z1128,(R Z5068 u112 112),Z1128,Z1128⟩,⟨Z1993,(R (R Z6246 u24 24) u88 88),Z1993,Z1993⟩,(R u128 Z2874 128)⟩,⟨⟨Z360,(R Z4604 u112 112),Z360,Z360⟩,⟨Z1370,Z5330,Z1370,Z1370⟩,⟨Z2204,(R (R Z6528 u92 92) u123 123),Z2204,Z2204⟩,Z3357⟩,⟨⟨(R Z562 u76 76),Z4867,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),(R Z5560 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),(R Z6906 u92 92),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z979,(R (R Z4984 u12 12) u76 76),Z979,Z979⟩,⟨(R u108 Z1846 108),Z6012,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2752 62),(R (R (R Z7673 u24 24) u88 88) u116 116),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,⟨(R Z1172 u24 24),(R Z5152 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2038,(R (R Z6354 u24 24) u88 88),Z2038,Z2038⟩,Z3016⟩,⟨⟨(R u1 Z408 1),(R (R Z4736 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,(R Z5377 u112 112),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6584,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3451⟩,⟨⟨Z722,(R (R Z4909 u12 12) u76 76),Z722,Z722⟩,⟨(R u93 Z1593 93),(R (R Z5627 u103 103) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z7120 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R Z4931 u12 12) u76 76),(R (R u80 (R Z828 u76 76) 80) u112 112),(R (R u80 (R Z828 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z173,(R (R Z3976 u12 12) u76 76),Z173,Z173⟩,⟨Z1018,(R (R Z5011 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1934,(R Z6092 u122 122),Z1934,Z1934⟩,⟨Z2796,(R (R Z7805 u116 116) u122 122),Z2796,Z2796⟩⟩,⟨⟨Z309,Z4332,Z309,Z309⟩,⟨(R u93 Z1293 93),Z5229,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6444 u123 123),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z495,Z4775,Z495,Z495⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6696 u123 123),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z4952 u12 12) u76 76),Z922,Z922⟩,⟨Z1770,(R Z5792 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4060 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1091,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1091,Z1091⟩,⟨Z1967,(R (R Z6186 u24 24) u88 88),Z1967,Z1967⟩,(R Z2838 u103 103)⟩,⟨⟨Z334,(R Z4449 u112 112),Z334,Z334⟩,⟨Z1350,(R Z5288 u103 103),Z1350,Z1350⟩,⟨Z2145,(R (R (R Z6482 u24 24) u88 88) u122 122),Z2145,Z2145⟩,Z3323⟩,⟨⟨(R Z534 u12 12),(R Z4841 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1506 29),Z5526,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z6829 u92 92),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,Z3582⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨Z953,(R (R Z4970 u12 12) u76 76),Z953,Z953⟩,⟨Z1819,(R Z5930 u116 116),Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R (R (R Z7646 u24 24) u88 88) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,(R (R (R Z4092 u12 12) u76 76) u103 103),Z263,Z263⟩,⟨(R Z1142 u88 88),(R Z5083 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1999,Z6258,Z1999,Z1999⟩,(R u49 Z2901 49)⟩,⟨⟨Z380,(R (R Z4632 u103 103) u112 112),Z380,Z380⟩,⟨Z1380,Z5342,Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z6540,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3375⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4875,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5567 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6977 u24 24) u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z983,(R (R Z4990 u12 12) u76 76),Z983,Z983⟩,⟨(R u108 Z1853 108),Z6030,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2764,(R (R Z7678 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z288,Z4194,Z288,Z288⟩,⟨Z1190,(R (R Z5167 u103 103) u112 112),Z1190,Z1190⟩,⟨Z2042,Z6384,Z2042,Z2042⟩,(R Z3021 u60 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4740 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1435 u60 60),(R Z5385 u112 112),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2301 45),(R Z6596 u123 123),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3458⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4913 u12 12) u76 76) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5658 u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z7210,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4937 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z5762 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R (R Z7338 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z3996,Z180,Z180⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z5016 u12 12) u76 76) u112 112),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1940,(R (R Z6122 u24 24) u88 88),Z1940,Z1940⟩,Z2806⟩,⟨⟨Z316,(R Z4340 u103 103),Z316,Z316⟩,⟨Z1309,(R Z5253 u112 112),Z1309,Z1309⟩,⟨(R u45 Z2084 45),(R (R Z6454 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z505,Z4787,Z505,Z505⟩,⟨(R u93 Z1494 93),Z5469,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z4956 u12 12) u76 76),Z927,Z927⟩,⟨Z1784,(R Z5807 u112 112),Z1784,Z1784⟩,⟨Z2640,(R (R Z7573 u24 24) u88 88),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4069 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,(R (R Z5041 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1973,(R Z6212 u116 116),Z1973,Z1973⟩,Z2843⟩,⟨⟨(R Z348 u103 103),Z4528,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R Z1357 u92 92) u122 122),Z5299,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u108 Z2164 108),(R Z6496 u92 92),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3328⟩,⟨⟨Z554,Z4850,Z554,Z554⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5533,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2385 45),Z6839,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,(R (R (R Z4974 u12 12) u76 76) u112 112),Z960,Z960⟩,⟨Z1825,Z5980,Z1825,Z1825⟩,⟨(R u62 Z2736 62),(R (R Z7655 u24 24) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z268,(R (R (R Z4103 u12 12) u76 76) u112 112),Z268,Z268⟩,⟨Z1146,(R Z5119 u103 103),Z1146,Z1146⟩,⟨Z2030,(R Z6270 u116 116),Z2030,Z2030⟩,(R (R Z2942 u122 122) u123 123)⟩,⟨⟨Z386,Z4660,Z386,Z386⟩,⟨Z1400,Z5351,Z1400,Z1400⟩,⟨(R u108 Z2220 108),Z6556,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3393⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4885,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5597,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7083 u24 24) u88 88),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,(R (R Z4995 u12 12) u76 76),Z988,Z988⟩,⟨(R u108 Z1862 108),Z6050,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2776,(R Z7689 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z292,Z4252,Z292,Z292⟩,⟨(R Z1196 u88 88),(R Z5178 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R (R Z6404 u24 24) u88 88),Z2047,Z2047⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z447 65),(R (R Z4744 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1470 29),(R Z5393 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2313 109),Z6616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3465⟩,⟨⟨Z750,(R (R Z4917 u12 12) u76 76),Z750,Z750⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5679,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R (R Z7230 u24 24) u88 88),Z2522,Z2522⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4941 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1757,Z5770,Z1757,Z1757⟩,⟨(R u49 Z2586 49),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z189 u76 76),Z4024,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1056 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1951,Z6140,Z1951,Z1951⟩,Z2817⟩,⟨⟨Z320,Z4369,Z320,Z320⟩,⟨Z1317,(R Z5263 u112 112),Z1317,Z1317⟩,⟨(R u109 Z2110 109),(R (R Z6462 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 Z3299 128)⟩,⟨⟨(R Z509 u76 76),Z4802,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5487 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6806 u24 24) u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z931,(R (R Z4960 u12 12) u76 76),Z931,Z931⟩,⟨Z1800,(R Z5827 u103 103),Z1800,Z1800⟩,⟨Z2651,(R (R (R Z7635 u24 24) u88 88) u92 92),Z2651,Z2651⟩⟩,⟨⟨Z244,(R (R Z4077 u12 12) u76 76),Z244,Z244⟩,⟨(R Z1117 u24 24),(R (R (R Z5047 u12 12) u76 76) u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1983,(R Z6228 u123 123),Z1983,Z1983⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z352 u103 103),(R Z4560 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1362,Z5309,Z1362,Z1362⟩,⟨Z2180,(R Z6516 u92 92),Z2180,Z2180⟩,Z3339⟩,⟨⟨Z558,Z4859,Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z5543 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R Z6850 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3852,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z969,(R (R Z4980 u12 12) u76 76),Z969,Z969⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R u62 Z2748 62),(R (R Z7662 u24 24) u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z277,(R (R Z4108 u12 12) u76 76),Z277,Z277⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨Z2034,Z6280,Z2034,Z2034⟩,(R u62 Z2965 62)⟩,⟨⟨(R u80 Z394 80),(R Z4696 u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R Z1409 u92 92) u123 123),Z5363,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R Z2241 u123 123),Z6570,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3412⟩,⟨⟨(R Z695 u16 16),(R (R Z4905 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),Z5607,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R (R Z7110 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3649⟩⟩,⟨⟨⟨Z147,Z3882,Z147,Z147⟩,⟨Z993,(R (R Z5001 u12 12) u76 76),Z993,Z993⟩,⟨(R u45 Z1885 45),Z6062,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2783,(R (R Z7706 u92 92) u116 116),Z2783,Z2783⟩⟩,⟨⟨Z296,Z4273,Z296,Z296⟩,⟨Z1200,Z5189,Z1200,Z1200⟩,⟨Z2051,Z6416,Z2051,Z2051⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z466,(R (R Z4750 u12 12) u76 76),Z466,Z466⟩,⟨(R u29 Z1477 29),Z5418,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6656 u116 116),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3491⟩,⟨⟨(R u80 Z759 80),(R (R Z4923 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1659,(R Z5709 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z7240 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z817 80),(R (R Z4928 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5731 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7284 u122 122),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z3898 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1004,(R (R Z5006 u12 12) u76 76),Z1004,Z1004⟩,⟨(R Z1920 u103 103),(R Z6078 u116 116),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2793,(R Z7742 u116 116),Z2793,Z2793⟩⟩,⟨⟨Z302,(R Z4293 u112 112),Z302,Z302⟩,⟨(R u93 Z1286 93),Z5209,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2075,Z6436,Z2075,Z2075⟩,Z3229⟩,⟨⟨(R Z483 u12 12),Z4767,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z5436,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6676,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R (R (R Z4947 u12 12) u76 76) u112 112),Z907,Z907⟩,⟨Z1762,(R Z5789 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2591 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,(R (R Z4055 u12 12) u76 76),Z194,Z194⟩,⟨(R u93 Z1077 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1962,Z6172,Z1962,Z1962⟩,(R Z2834 u103 103)⟩,⟨⟨Z329,Z4420,Z329,Z329⟩,⟨Z1327,Z5281,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3319⟩,⟨⟨Z528,Z4831,Z528,Z528⟩,⟨(R u29 Z1503 29),(R Z5502 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R (R (R Z6823 u24 24) u88 88) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z4967 u12 12) u76 76),Z941,Z941⟩,⟨Z1815,(R Z5853 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R (R (R (R Z7641 u24 24) u88 88) u92 92) u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z258,(R (R Z4088 u12 12) u76 76),Z258,Z258⟩,⟨Z1131,Z5072,Z1131,Z1131⟩,⟨Z1995,(R (R Z6248 u24 24) u88 88),Z1995,Z1995⟩,(R u128 Z2880 128)⟩,⟨⟨Z366,Z4608,Z366,Z366⟩,⟨Z1374,(R Z5335 u112 112),Z1374,Z1374⟩,⟨Z2205,Z6534,Z2205,Z2205⟩,Z3359⟩,⟨⟨(R Z563 u76 76),(R Z4868 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z5561 u103 103) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z980,(R (R Z4985 u12 12) u76 76),Z980,Z980⟩,⟨Z1848,Z6016,Z1848,Z1848⟩,⟨(R u62 Z2754 62),(R (R (R Z7674 u24 24) u88 88) u116 116),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z285,Z4152,Z285,Z285⟩,⟨(R Z1173 u24 24),Z5158,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2039,(R (R Z6356 u24 24) u88 88),Z2039,Z2039⟩,Z3017⟩,⟨⟨(R u1 Z414 1),(R (R Z4737 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1415,Z5378,Z1415,Z1415⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z6588,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,Z3452⟩,⟨⟨Z724,(R (R Z4910 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1594 93),Z5642,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),(R Z7131 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R (R Z4932 u12 12) u76 76) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112),(R (R u80 (R Z829 u76 76) 80) u112 112)⟩,⟨Z1712,(R Z5746 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z3980,Z174,Z174⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5012 u12 12) u76 76),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1935,(R Z6094 u123 123),Z1935,Z1935⟩,⟨Z2797,(R (R Z7806 u116 116) u123 123),Z2797,Z2797⟩⟩,⟨⟨Z310,Z4334,Z310,Z310⟩,⟨(R u93 Z1299 93),(R Z5230 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R (R Z6449 u24 24) u88 88) u92 92),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z502,(R Z4776 u103 103),Z502,Z502⟩,⟨(R u93 Z1491 93),(R Z5456 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R (R Z6704 u122 122) u123 123),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R (R Z4953 u12 12) u76 76),Z923,Z923⟩,⟨Z1771,(R Z5795 u103 103),Z1771,Z1771⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R Z7569 u24 24) u88 88),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4064 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1095,Z1095⟩,⟨Z1969,(R Z6192 u92 92),Z1969,Z1969⟩,(R Z2839 u103 103)⟩,⟨⟨Z340,(R Z4452 u112 112),Z340,Z340⟩,⟨(R Z1354 u92 92),(R Z5291 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2146,(R (R (R Z6484 u24 24) u88 88) u122 122),Z2146,Z2146⟩,Z3325⟩,⟨⟨(R Z536 u12 12),Z4842,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5527 u112 112),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2382,(R Z6830 u92 92),Z2382,Z2382⟩,Z3585⟩⟩,⟨⟨⟨Z88,Z3832,Z88,Z88⟩,⟨Z954,(R (R (R Z4971 u12 12) u76 76) u103 103),Z954,Z954⟩,⟨Z1821,(R Z5946 u123 123),Z1821,Z1821⟩,⟨(R u113 Z2720 113),(R (R Z7647 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z264,(R (R Z4096 u12 12) u76 76),Z264,Z264⟩,⟨(R Z1143 u88 88),Z5084,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2000,Z6260,Z2000,Z2000⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 Z381 80),(R Z4636 u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1381,Z5345,Z1381,Z1381⟩,⟨(R Z2212 u44 44),(R Z6546 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3382⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4878 u103 103) u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5577 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6984 u92 92),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R (R Z4991 u12 12) u76 76),Z984,Z984⟩,⟨(R u108 Z1855 108),Z6034,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2770,(R (R (R Z7679 u24 24) u88 88) u122 122),Z2770,Z2770⟩⟩,⟨⟨Z289,Z4200,Z289,Z289⟩,⟨Z1191,(R Z5171 u103 103),Z1191,Z1191⟩,⟨Z2044,Z6388,Z2044,Z2044⟩,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4741 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5386,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2303 45),(R Z6605 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3460⟩,⟨⟨(R Z746 u16 16),(R (R Z4914 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5664 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7216 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4938 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1750,(R Z5764 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R (R Z7339 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z183,Z4012,Z183,Z183⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R Z5017 u12 12) u76 76),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1943,(R (R Z6124 u24 24) u88 88),Z1943,Z1943⟩,Z2807⟩,⟨⟨Z317,Z4344,Z317,Z317⟩,⟨Z1311,Z5257,Z1311,Z1311⟩,⟨(R u45 Z2095 45),(R (R Z6456 u24 24) u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z506 u76 76),Z4789,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5476 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6737 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z928,(R (R Z4957 u12 12) u76 76),Z928,Z928⟩,⟨Z1788,(R (R Z5818 u103 103) u112 112),Z1788,Z1788⟩,⟨Z2647,(R (R (R Z7576 u24 24) u88 88) u123 123),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4072 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,(R (R (R Z5042 u12 12) u76 76) u112 112),Z1112,Z1112⟩,⟨Z1974,Z6216,Z1974,Z1974⟩,Z2846⟩,⟨⟨(R Z349 u103 103),(R Z4533 u112 112),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1358 u122 122),Z5302,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2171,(R Z6500 u92 92),Z2171,Z2171⟩,Z3331⟩,⟨⟨Z555,(R Z4851 u103 103),Z555,Z555⟩,⟨(R u93 Z1527 93),Z5535,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6840,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z962,(R (R Z4975 u12 12) u76 76),Z962,Z962⟩,⟨Z1828,(R (R Z5982 u24 24) u88 88),Z1828,Z1828⟩,⟨(R u62 Z2742 62),(R (R (R Z7657 u24 24) u88 88) u122 122),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z270,(R (R (R Z4104 u12 12) u76 76) u112 112),Z270,Z270⟩,⟨(R Z1147 u88 88),Z5120,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2031,(R Z6272 u116 116),Z2031,Z2031⟩,(R u62 Z2952 62)⟩,⟨⟨(R u80 Z388 80),(R Z4673 u112 112),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1403,Z5353,Z1403,Z1403⟩,⟨(R u108 Z2222 108),(R Z6560 u122 122),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3395⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4894 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5599,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,(R (R Z4996 u12 12) u76 76),Z989,Z989⟩,⟨(R Z1867 u116 116),(R (R Z6054 u24 24) u88 88),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2779,(R (R Z7691 u92 92) u116 116),Z2779,Z2779⟩⟩,⟨⟨Z293,Z4254,Z293,Z293⟩,⟨(R Z1197 u88 88),Z5179,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R Z6408 u92 92),Z2048,Z2048⟩,(R u62 Z3175 62)⟩,⟨⟨Z455,(R (R Z4745 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1471 29),(R Z5408 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2314 109),(R Z6620 u122 122),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3467⟩,⟨⟨(R u80 Z755 80),(R (R Z4920 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5682 u103 103) u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7233 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4942 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1758,Z5775,Z1758,Z1758⟩,⟨(R u49 Z2587 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z190,(R Z4032 u112 112),Z190,Z190⟩,⟨(R u29 Z1057 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1953,(R Z6148 u116 116),Z1953,Z1953⟩,Z2820⟩,⟨⟨Z321,Z4384,Z321,Z321⟩,⟨Z1321,(R Z5269 u103 103),Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R (R Z6464 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z511 u76 76),Z4815,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1499 93),(R Z5489 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z932,(R (R (R Z4961 u12 12) u76 76) u112 112),Z932,Z932⟩,⟨Z1811,(R (R Z5828 u103 103) u112 112),Z1811,Z1811⟩,⟨(R Z2652 u60 60),(R (R (R (R Z7637 u24 24) u88 88) u92 92) u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z247,(R (R Z4079 u12 12) u76 76),Z247,Z247⟩,⟨(R Z1118 u24 24),(R (R (R Z5050 u12 12) u76 76) u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1984,Z6238,Z1984,Z1984⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z353,(R Z4592 u103 103),Z353,Z353⟩,⟨Z1364,Z5314,Z1364,Z1364⟩,⟨(R Z2187 u122 122),(R Z6518 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3341⟩,⟨⟨(R Z559 u76 76),(R Z4860 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1532 93),Z5552,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2396 45),(R Z6857 u116 116),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z970,(R (R Z4981 u12 12) u76 76),Z970,Z970⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨(R u62 Z2749 62),(R (R Z7663 u24 24) u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z281,(R (R Z4117 u12 12) u76 76),Z281,Z281⟩,⟨(R Z1169 u24 24),(R Z5133 u112 112),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2035,(R Z6284 u122 122),Z2035,Z2035⟩,(R Z2970 u60 60)⟩,⟨⟨(R u80 Z397 80),(R (R Z4733 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z5368 u112 112),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u108 Z2270 108),Z6572,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3417⟩,⟨⟨Z696,(R (R Z4906 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1590 93),(R Z5612 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7112 u24 24) u88 88) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3651⟩⟩,⟨⟨⟨Z160,Z3883,Z160,Z160⟩,⟨Z997,(R (R Z5002 u12 12) u76 76),Z997,Z997⟩,⟨(R u45 Z1886 45),Z6064,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2784 u126 126),(R Z7707 u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z297,Z4274,Z297,Z297⟩,⟨Z1254,Z5194,Z1254,Z1254⟩,⟨Z2053,Z6420,Z2053,Z2053⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z469,Z4753,Z469,Z469⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5426 u112 112),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),(R Z6660 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3493⟩,⟨⟨Z776,(R (R Z4924 u12 12) u76 76),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5720 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7242 u92 92) u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30980 ok30980)
