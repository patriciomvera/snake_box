import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163071557696) (lf 57349) (lf 57349)) (node (lf 130304007577741) (lf 129752774836304) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 8560172052492199690288) (lf 13758980235) (lf 13758980235)) (lf 17114734827)) (node (node (lf 13624254603) (lf 8265006131814288850990) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 9002839845076273135624) (lf 101716973740197) (lf 101716973740197)) (lf 48934106587207) (lf 1112522164304265398)) (node (node (lf 10182981046450943836164) (lf 1098963530357309448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548459) (lf 738668409583337486) (lf 1548459) (lf 1548459)) (lf 8389369933) (lf 3326247)) (node (node (lf 98967590576260) (lf 972867689868099620) (lf 98967590576260) (lf 98967590576260)) (node (lf 11953868503918762827780) (lf 9002758795676143108132) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16443547813) (lf 3309941))) (node (node (node (lf 4630814725) (lf 1736788) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155303) (lf 6493884492663606050824) (lf 105015240155303) (lf 105015240155303)) (node (lf 990904631520952460) (lf 9076689898154307928120) (lf 990904631520952460) (lf 990904631520952460)) (lf 7584194641)) (node (node (lf 112710479093893) (lf 117660629778496) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 1062924286098538504) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 118211661586583) (lf 9335178535360133824700)) (node (node (lf 10256777031044682629126) (lf 1044920335097200652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 9002839848374808018958) (lf 4362575901) (lf 4362575901)) (lf 6510338079) (lf 3408193)) (node (node (lf 3288653861) (lf 1044926383417786406) (lf 3288653861) (lf 3288653861)) (node (lf 118210990497927) (lf 8560172045895129923620) (lf 118210990497927) (lf 118210990497927)) (lf 1892519) (lf 105563585773596))) (node (node (node (lf 2617368583) (lf 94568469331996) (lf 2617368583) (lf 2617368583)) (node (lf 4362477615) (lf 7231799291609604079624) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 1098986069003206724) (lf 5436448841) (lf 5436448841)) (lf 16577880275)) (node (node (lf 96217938911371) (lf 9298239989218691383372) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107859607) (lf 8707502790911056789516) (lf 101717107859607) (lf 101717107859607)) (lf 119311441764553) (lf 3219847)) (node (node (lf 253979) (lf 1044920335231418382) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 6494001592850987663380) (lf 1564735) (lf 1564735)) (lf 15101321433) (lf 3391821)) (node (node (lf 3825606665) (lf 1130522265537675312) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745223) (lf 9076843009546522525732) (lf 57730333745223) (lf 57730333745223)) (lf 1925291) (lf 1294366))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (node (lf 131954281685166) (lf 747672310303211528) (lf 131954281685166) (lf 131954281685166)) (node (lf 64327403610133) (lf 1108015258624950352) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513980596)) (node (node (lf 5436219405) (lf 747682759421771784) (lf 5436219405) (lf 5436219405)) (node (lf 3825655861) (lf 1062926485121794060) (lf 3825655861) (lf 3825655861)) (lf 1827019) (lf 3326231)) (node (node (lf 10671546511) (lf 792718756635082774) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 828744800177422358) (lf 17114325175) (lf 17114325175)) (lf 1876069) (lf 3539291)) (node (node (lf 59926403915789) (lf 1130533261190987832) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906183) (lf 891803991053746214) (lf 128107668906183) (lf 128107668906183)) (lf 139104396091621) (lf 105564793733166)))) (node (node (node (node (lf 1138821) (lf 1572928) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 1044953871208480856) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 9076689893756261417008) (lf 44535388872717) (lf 44535388872717)) (lf 17114734767)) (node (node (lf 7453250302387237781643) (lf 138550143057966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573477) (lf 7969876220142187741192) (lf 134702322573477) (lf 134702322573477)) (lf 48934106488855) (lf 1040507)) (node (node (lf 99516339626117) (lf 1130481581190922252) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 9076536752677232869390) (lf 1564843) (lf 1564843)) (lf 15101305037) (lf 3506477)) (node (node (lf 1026919682631049348) (lf 1130537657895387172) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125907840344261) (lf 792723699739787300) (lf 125907840344261) (lf 125907840344261)) (lf 7986815079) (lf 3449251))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 5534662808028219293704) (lf 11879702671) (lf 11879702671)) (node (lf 1062970472097415308) (lf 8560262128882793775160) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7584161841)) (node (node (lf 918820095354028164) (lf 139650862661696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772698647) (lf 8707908112678497615880) (lf 31339772698647) (lf 31339772698647)) (lf 9076798002144061571222) (lf 8523849825)) (node (node (lf 118208171532435) (lf 1130485979371716622) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094009373) (lf 891790796914212878) (lf 4094009373) (lf 4094009373)) (lf 1040479) (lf 3178821)) (node (node (lf 3825606695) (lf 1130537658029604902) (lf 3825606695) (lf 3825606695)) (node (lf 117661167575174) (lf 8560181053094384680996) (lf 117661167575174) (lf 117661167575174)) (lf 1908841) (lf 131951865233436))) (node (node (node (lf 4765048839) (lf 9298023790048298139676) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446957) (lf 6493992579054663139336) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 972886377069412422) (lf 5839167571) (lf 5839167571)) (lf 2007157)) (node (node (lf 95667109314694) (lf 131956428636256) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 6789140486433576091660) (lf 135801968418983) (lf 135801968418983)) (lf 119311374647496) (lf 3514795)) (node (node (lf 1269899) (lf 1130538755930636302) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 6493992586751244533782) (lf 8523358271) (lf 8523358271)) (lf 942181) (lf 3359055)) (node (node (lf 1400875) (lf 1130533260654116912) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 792724799251415078) (lf 57729796874309) (lf 57729796874309)) (lf 62129722466349) (lf 98967589650476))) (node (node (node (lf 9195012228) (lf 138549069316126) (lf 9195012228) (lf 9195012228)) (node (lf 12148170899) (lf 9002758780282980319240) (lf 12148170899) (lf 12148170899)) (lf 121510599237781) (lf 2023543)) (node (node (lf 1225023082331209736) (lf 828747552714588168) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 105565532897460) (lf 6051207674188580175886) (lf 105565532897460) (lf 105565532897460)) (lf 2056403) (lf 3473693)) (node (node (lf 12953313437) (lf 747687708499165220) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 891795194960723990) (lf 1581121) (lf 1581121)) (lf 7852630117) (lf 3514795)) (node (node (lf 90673421238059478307602444) (lf 138001863278660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502109321) (lf 8707908129171172032550) (lf 119310502109321) (lf 119310502109321)) (lf 139104396091565) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 1638472) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1130537662458789992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9076770958549554233392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131957100691630)) (node (node (lf 5167620109) (lf 138550545711156) (lf 5167620109) (lf 5167620109)) (node (lf 101716973625493) (lf 9076680864566774104072) (lf 101716973625493) (lf 101716973625493)) (lf 119311441748167) (lf 2056427)) (node (node (lf 954848892909928580) (lf 792718755963994124) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466523) (lf 6789194530728616263694) (lf 1466523) (lf 1466523)) (lf 16980353237) (lf 3522863)) (node (node (lf 100617059360903) (lf 1130504672680280102) (lf 100617059360903) (lf 100617059360903)) (node (lf 954875284611965060) (lf 9002803831672416895012) (lf 954875284611965060) (lf 954875284611965060)) (lf 7986798631) (lf 3506557))) (node (node (node (lf 11074183301) (lf 139653010145376) (lf 11074183301) (lf 11074183301)) (node (lf 11745419407) (lf 6789041405042750504968) (lf 11745419407) (lf 11745419407)) (node (lf 1504253957957533710) (lf 891820483728162884) (lf 1504253957957533710) (lf 1504253957957533710)) (lf 16175177905)) (node (node (lf 918828892453707908) (lf 116561655005256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424633159703) (lf 5534662810227242549260) (lf 65424633159703) (lf 65424633159703)) (lf 1777753) (lf 8523620417)) (node (node (lf 118209782210711) (lf 792718756098211854) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 1044913185855504398) (lf 12953559213) (lf 12953559213)) (lf 17114603743) (lf 3293509)) (node (node (lf 7046897703) (lf 882802294390292528) (lf 7046897703) (lf 7046897703)) (node (lf 1646665) (lf 972867685371740196) (lf 1646665) (lf 1646665)) (lf 131957033582820) (lf 94568603549726))) (node (node (node (lf 13355786375) (lf 7084333437505344225310) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 738665111048454152) (lf 7583834161) (lf 7583834161)) (node (lf 16309215443) (lf 1107994367903793222) (lf 16309215443) (lf 16309215443)) (lf 13724904574675183108148)) (node (node (lf 1006739465) (lf 139654083887216) (lf 1006739465) (lf 1006739465)) (node (lf 135801968320663) (lf 7305703363693911605260) (lf 135801968320663) (lf 135801968320663)) (lf 778315) (lf 3408145)) (node (node (lf 10537312397) (lf 792718756500865044) (lf 10537312397) (lf 10537312397)) (node (lf 8523341871) (lf 8560027923010472411158) (lf 8523341871) (lf 8523341871)) (lf 1594336947366314084) (lf 3424599)) (node (node (lf 15772000427) (lf 882806692436803640) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 9002803832771928522790) (lf 57729259970569) (lf 57729259970569)) (lf 110016824881924623630434348) (lf 116559775957036))) (node (node (node (lf 13422895238) (lf 105564659515436) (lf 13422895238) (lf 13422895238)) (node (lf 16308920467) (lf 792708306576998408) (lf 16308920467) (lf 16308920467)) (lf 134704470204565) (lf 140204310421719)) (node (node (lf 12013707411) (lf 85221278613512) (lf 12013707411) (lf 12013707411)) (node (lf 12886417588) (lf 675618014800035854) (lf 12886417588) (lf 12886417588)) (lf 9224371956932425629850) (lf 3408159)) (node (node (lf 12886196380) (lf 828752501791981604) (lf 12886196380) (lf 12886196380)) (node (lf 12953575601) (lf 9076861016248450646038) (lf 12953575601) (lf 12953575601)) (lf 15906709733) (lf 3260777)) (node (node (lf 95119232770189) (lf 1044943975603830854) (lf 95119232770189) (lf 95119232770189)) (node (lf 972888033719779464) (lf 7231952435987167510576) (lf 972888033719779464) (lf 972888033719779464)) (lf 130307497500845) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 138552156323916) (lf 4630585349) (lf 4630585349)) (node (lf 11142112670088899674126) (lf 1130538762238869612) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 130306960629957) (lf 8560172056890246201400) (lf 130306960629957) (lf 130306960629957)) (lf 1974385)) (node (node (lf 95118293049483) (lf 138550679928886) (lf 95118293049483) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 8707754990291166740488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 122610110881943) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 882790748511567884) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 7305739393590442262542) (lf 2056347) (lf 2056347)) (lf 16980353181) (lf 3391803)) (node (node (lf 126456052433063) (lf 1130512369261789222) (lf 126456052433063) (lf 126456052433063)) (node (lf 1630279) (lf 7969822192339821985828) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 94568469331996))) (node (node (node (lf 1543577607) (lf 2064508) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 8559928836122088685576) (lf 35737416622125) (lf 35737416622125)) (node (lf 663625) (lf 9002902928456405270596) (lf 663625) (lf 663625)) (lf 7986913395)) (node (node (lf 385039) (lf 116561923440716) (lf 385039) (lf 385039)) (node (lf 135802102669491) (lf 6789041407241773760524) (lf 135802102669491) (lf 135802102669491)) (lf 1549287205854937160) (lf 7584096321)) (node (node (lf 963870386419851410) (lf 1130511268139532302) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 6493992585651732906004) (lf 16980091061) (lf 16980091061)) (lf 17114587295) (lf 3260743)) (node (node (lf 7046832165) (lf 96767425773616) (lf 7046832165) (lf 7046832165)) (node (lf 40136939708425) (lf 1107975676206120996) (lf 40136939708425) (lf 40136939708425)) (lf 131957033566408) (lf 105563719991326))) (node (node (node (lf 11208417415) (lf 9371729702649489375262) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 9002749773083725561864) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1044953867785797712) (lf 1744981) (lf 1744981)) (lf 139104664461493)) (node (node (lf 5435940873) (lf 1130481580922486792) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 828739302619283468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 137998642053140) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 7305703369191469744150) (lf 12953575583) (lf 12953575583)) (lf 1925351) (lf 3293529)) (node (node (lf 1417261) (lf 972878684984377400) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 8560118003799113007142) (lf 57730333745161) (lf 57730333745161)) (lf 132507057873069) (lf 138550008840236))) (node (node (node (lf 2885804043) (lf 138550008840236) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864357) (lf 828737103596027912) (lf 64325255864357) (lf 64325255864357)) (lf 9002984002601856041108) (lf 140204310192311)) (node (node (lf 14161436819) (lf 1044920334828765192) (lf 14161436819) (lf 14161436819)) (node (lf 516139) (lf 6493992582353198022670) (lf 516139) (lf 516139)) (lf 6510321693) (lf 3522847)) (node (node (lf 3557138469) (lf 90165322481691) (lf 3557138469) (lf 3557138469)) (node (lf 12953526449) (lf 747687703466000420) (lf 12953526449) (lf 12953526449)) (lf 16443613413) (lf 3285391)) (node (node (lf 97318390243469) (lf 118757658394704) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874296242312) (lf 8707691961886615994416) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 8855504637150434525356) (lf 131953610063926))))) (node (node (node (node (node (lf 155653) (lf 116561118134336) (lf 155653) (lf 155653)) (node (lf 103915460010125) (lf 138004547862608) (lf 103915460010125) (lf 103915460010125)) (node (lf 128656552321162) (lf 891809488611885104) (lf 128656552321162) (lf 128656552321162)) (lf 16175161519)) (node (node (lf 11476787339) (lf 8855301942174068244526) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 9076626821371245559816) (lf 101716973740181) (lf 101716973740181)) (lf 48934106587159) (lf 1144050110474928310)) (node (node (lf 10182981059645083369476) (lf 1130537656016338952) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548443) (lf 7969732108252646506510) (lf 1548443) (lf 1548443)) (lf 6241755165) (lf 3375405)) (node (node (lf 125356406571173) (lf 1044925283906158628) (lf 125356406571173) (lf 125356406571173)) (node (lf 11953940561512800755716) (lf 6789194542823244169252) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15369543845) (lf 3162487))) (node (node (node (lf 9463472261) (lf 138552693194836) (lf 9463472261) (lf 9463472261)) (node (lf 97318524477583) (lf 6789032397843495747592) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062962225558880396) (lf 1044936275599687736) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584194609)) (node (node (lf 112711552835717) (lf 9371909865326282195008) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424645268) (lf 1098953083654373384) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804116066455) (lf 2089087)) (node (node (lf 10256777044238822162438) (lf 1130531059214909452) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 9076626824669780443150) (lf 4094074925) (lf 4094074925)) (lf 778327) (lf 3440961)) (node (node (lf 3825524773) (lf 1130531060959739942) (lf 3825524773) (lf 3825524773)) (node (lf 127007083520135) (lf 8707745998485074772004) (lf 127007083520135) (lf 127007083520135)) (lf 16577781959) (lf 112160655638556))) (node (node (node (lf 4764852231) (lf 95667980976156) (lf 4764852231) (lf 4764852231)) (node (lf 7583703087) (lf 7969669054559328321544) (lf 7583703087) (lf 7583703087)) (node (lf 6510223437) (lf 8560262135479863541828) (lf 6510223437) (lf 6510223437)) (lf 16577880243)) (node (node (lf 96217938911367) (lf 138552156323916) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 9002650696090946486284) (lf 135802102669479) (lf 135802102669479)) (lf 123709622509769) (lf 3318163)) (node (node (lf 1286299) (lf 1130531059349127182) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 8560117993903508357140) (lf 4362592311) (lf 4362592311)) (lf 15101305049) (lf 3457357)) (node (node (lf 7046897713) (lf 1044931880975925296) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 9076861023945032040484) (lf 48933166964745) (lf 48933166964745)) (lf 1941613) (lf 138549069316126))) (node (node (node (lf 73735) (lf 112160789856286) (lf 73735) (lf 73735)) (node (lf 131954281685164) (lf 7969741112153366380552) (lf 131954281685164) (lf 131954281685164)) (node (lf 64327135043605) (lf 9076861052532334362712) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513849524)) (node (node (lf 5436219401) (lf 1130494775062216712) (lf 5436219401) (lf 5436219401)) (node (lf 4362543159) (lf 9076861010750892507148) (lf 4362543159) (lf 4362543159)) (lf 2056415) (lf 3375389)) (node (node (lf 12819095703) (lf 828747553654112278) (lf 12819095703) (lf 12819095703)) (node (lf 12819226783) (lf 7969822184643240591382) (lf 12819226783) (lf 12819226783)) (lf 7315726437) (lf 3318163)) (node (node (lf 90671650296583557193433100) (lf 1130537659237564472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125705) (lf 8560181054193896308774) (lf 119310502125705) (lf 119310502125705)) (lf 132507057823949) (lf 112161863598126)))) (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 1130533263338471512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 1044931877553176624) (lf 59928820162573) (lf 59928820162573)) (lf 17114685615)) (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (node (lf 103916265447589) (lf 8560172030501967134728) (lf 103916265447589) (lf 103916265447589)) (lf 65426915254295) (lf 2072827)) (node (node (lf 117108525670533) (lf 738675560435449868) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 6494001589552452780046) (lf 1564827) (lf 1564827)) (lf 16980386013) (lf 3359023)) (node (node (lf 1368103) (lf 792724804284579878) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7969786163542802956324) (lf 112713432342661) (lf 112713432342661)) (lf 7047274567) (lf 3187075))) (node (node (node (lf 10000375941) (lf 131956428636256) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 6051171642093026263048) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436399631) (lf 9076770962947600744504) (lf 5436399631) (lf 5436399631)) (lf 62129454063665)) (node (node (lf 918828891447050372) (lf 8855355999663247949896) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 9003056017858387312648) (lf 65424767508503) (lf 65424767508503)) (lf 9076770979996205891734) (lf 8523849793)) (node (node (lf 118209782145171) (lf 738675560569667598) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 7969885230639977381902) (lf 8389107757) (lf 8389107757)) (lf 778271) (lf 3195205)) (node (node (lf 3288653833) (lf 1130538757541249062) (lf 3288653833) (lf 3288653833)) (node (lf 126457260597382) (lf 8707755005684329529380) (lf 126457260597382) (lf 126457260597382)) (lf 13282160193960349040712) (lf 1277980))) (node (node (node (lf 9597689991) (lf 112160655638556) (lf 9597689991) (lf 9597689991)) (node (lf 7583703085) (lf 6789140484234552836104) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 1044943972181082182) (lf 14430150867) (lf 14430150867)) (lf 68727329415253)) (node (node (lf 95668115988618) (lf 138553498501216) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418967) (lf 7305649320498383061004) (lf 135801968418967) (lf 135801968418967)) (lf 123159866671304) (lf 3547567)) (node (node (lf 1286173) (lf 1130493676355878932) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 6789140491931134230550) (lf 4228309039) (lf 4228309039)) (lf 876647) (lf 3457359)) (node (node (lf 3154485291) (lf 1130537658700693552) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 7969786164642314584102) (lf 44535120437257) (lf 44535120437257)) (lf 68726792233005) (lf 100067101294636))) (node (node (node (lf 109960357789828) (lf 139648580960286) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 6789194527430081380360) (lf 16308936883) (lf 16308936883)) (lf 134704738771141) (lf 69826975031351)) (node (node (lf 1204243) (lf 1130504670667014152) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 6124994650483552600078) (lf 105565532897460) (lf 105565532897460)) (lf 1728667) (lf 3490077)) (node (node (lf 15100797085) (lf 1130494776941264932) (lf 15100797085) (lf 15100797085)) (node (lf 11806208975238779568176) (lf 972859988790345750) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7315693637) (lf 3195235)) (node (node (lf 97318390292645) (lf 1130531062973005892) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 9003056034351061729318) (lf 128106595131529) (lf 128106595131529)) (lf 132507057627309) (lf 139649654702126)))) (node (node (node (node (lf 80273610948740) (lf 117661435084876) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 1130538761970434152) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 9076861030542101807152) (lf 130305886871749) (lf 130305886871749)) (lf 139654084772014)) (node (node (lf 5167751181) (lf 139650057355316) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025317) (lf 891787498379329544) (lf 134702591025317) (lf 134702591025317)) (lf 135804250415315) (lf 8389566573)) (node (node (lf 954862087519248530) (lf 1130500272888872972) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 2056371) (lf 792711605111881742) (lf 2056371) (lf 2056371)) (lf 14832803997) (lf 3391797)) (node (node (lf 127005875364007) (lf 882796796832153638) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878649892996) (lf 9076590807967389319204) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 6912794663) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1966192) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 7231763262812585050120) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 7969885260326791331908) (lf 6510223437) (lf 6510223437)) (lf 16175145137)) (node (node (lf 1171471) (lf 131954818023496) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 6051171644292049518604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53332287348821) (lf 8389533793)) (node (node (lf 118209782145159) (lf 1130500273023090702) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 1062927584633421838) (lf 16980123837) (lf 16980123837)) (lf 15101321375) (lf 3162439)) (node (node (lf 7046750217) (lf 1130511270421233712) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453701) (lf 1044925280483409956) (lf 44535120453701) (lf 44535120453701)) (lf 1080992019110461640) (lf 95668115193886))) (node (node (node (lf 10134610055) (lf 8855220868584682405918) (lf 10134610055) (lf 10134610055)) (node (lf 106114751783085) (lf 7969732104954111623176) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 8560262136579375169606) (lf 14430134419) (lf 14430134419)) (lf 139104664576213)) (node (node (lf 3288457229) (lf 139654889193596) (lf 3288457229) (lf 3288457229)) (node (lf 7010591510958326464662) (lf 792710505600253964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 104576584825608356753915930) (lf 3457297)) (node (node (lf 12684861589) (lf 1130500273425743892) (lf 12684861589) (lf 12684861589)) (node (lf 8523341855) (lf 6789149499130388987926) (lf 8523341855) (lf 8523341855)) (lf 1892581) (lf 3178841)) (node (node (lf 11745452171) (lf 891813891691561016) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 7305739406784581795878) (lf 57730333810761) (lf 57730333810761)) (lf 110016824881924623227781164) (lf 117659287601196))) (node (node (node (lf 13422895236) (lf 7822338316140471222316) (lf 13422895236) (lf 13422895236)) (node (lf 1089971177462849682) (lf 8560081958509419560968) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 9003002018649834406084) (lf 140204310421687)) (node (node (lf 14161191059) (lf 137997836746760) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 7969669057857863204878) (lf 499755) (lf 499755)) (lf 6510321749) (lf 3440927)) (node (node (lf 15033680028) (lf 1130504672546062372) (lf 15033680028) (lf 15033680028)) (node (lf 106115557171377) (lf 6494001601647080685604) (lf 106115557171377) (lf 106115557171377)) (lf 16443580645) (lf 3309929)) (node (node (lf 130303739125925) (lf 1130531063107223622) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044945627757707400) (lf 7305739412282139934768) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104127393965) (lf 105565330604086)))) (node (node (node (node (lf 1409392645) (lf 139651667968076) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 5239505895649074839560) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 891813886658396216) (lf 121509793800333) (lf 121509793800333)) (lf 7584194665)) (node (node (lf 112710479093899) (lf 112163071557696) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 9002902895471056437256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804250415303) (lf 1139548161054703804)) (node (node (lf 47832446984211) (lf 1130512367516958732) (lf 47832446984211) (lf 47832446984211)) (node (lf 9224227824150015983770) (lf 828740402130911246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6510338135) (lf 3522875)) (node (node (lf 126455515504774) (lf 137999850012710) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839069255) (lf 8560118002699601379364) (lf 5839069255) (lf 5839069255)) (lf 15638257831) (lf 95667980976156))) (node (node (node (lf 2617319431) (lf 2080894) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 8707502788712033533960) (lf 3288719405) (lf 3288719405)) (node (lf 7584096337) (lf 972885277557784644) (lf 7584096337) (lf 7584096337)) (lf 16577896691)) (node (node (lf 25840603750411) (lf 9298113888429124780108) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015777091751) (lf 7231763265011608305676) (lf 105015777091751) (lf 105015777091751)) (lf 1549291054346977352) (lf 1729451533659799616)) (node (node (lf 963870385950048390) (lf 1130512367651176462) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 6789140490831622602772) (lf 12684992669) (lf 12684992669)) (lf 1843297) (lf 3293511)) (node (node (lf 3825508361) (lf 138000521101360) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852103) (lf 8560262117887677497380) (lf 48933703852103) (lf 48933703852103)) (lf 1941739) (lf 112160789856286))) (node (node (node (lf 13355901063) (lf 98966650126366) (lf 13355901063) (lf 13355901063)) (node (lf 105564995961004) (lf 6494001586253917896712) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972369477) (lf 1062968266563715152) (lf 48933972369477) (lf 48933972369477)) (lf 139104664330421)) (node (node (lf 5436219407) (lf 1130484879457419272) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651826838) (lf 7969822179145682452492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056413) (lf 3277077)) (node (node (lf 1302559) (lf 1130537656821645332) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7969786155846221561878) (lf 17114341567) (lf 17114341567)) (lf 1990887) (lf 3342681)) (node (node (lf 26941055082509) (lf 1044936279022436408) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 8707691956389057855526) (lf 119310502125765) (lf 119310502125765)) (lf 139104127639757) (lf 139649520484396))) (node (node (node (lf 5033287691) (lf 139649520484396) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864341) (lf 7969822176946659196936) (lf 64325255864341) (lf 64325255864341)) (lf 9003002017000365523092) (lf 1144050111280365782)) (node (node (lf 7748434236364146507923) (lf 1130531058946473992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 6789140487533087719438) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6241820749) (lf 3162407)) (node (node (lf 99517413499013) (lf 90170356006948) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 7969741127546529169444) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676933) (lf 3482023)) (node (node (lf 130304007577765) (lf 138003205521488) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 9076626843361478115376) (lf 1663051) (lf 1663051)) (lf 9298240007368015970476) (lf 1490998))))) (node (node (node (node (node (lf 1161938600137375748) (lf 123158187999296) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739076749) (lf 138005084799056) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 7969885249331675054128) (lf 1679437) (lf 1679437)) (lf 17114734823)) (node (node (lf 13624270987) (lf 105564793733166) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025331) (lf 7305793433487435923464) (lf 134702591025331) (lf 134702591025331)) (lf 52232775720983) (lf 9372058511608756486326)) (node (node (lf 99516339626131) (lf 1130538755527983112) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 8560027918612425900046) (lf 2056381) (lf 2056381)) (lf 8389369885) (lf 3391789)) (node (node (lf 125355869642884) (lf 1130531060825522212) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940565910847266820) (lf 7231916400593078714404) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9003074085041038983332) (lf 3252619))) (node (node (node (lf 10000343173) (lf 139652204838996) (lf 10000343173) (lf 10000343173)) (node (lf 11879702695) (lf 630578719991365640) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464460) (lf 1098979471933440056) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129722499121)) (node (node (lf 112711552966797) (lf 131954281152576) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 8560262102494514708488) (lf 1499191) (lf 1499191)) (lf 9076798002144061571270) (lf 1148555360443547838)) (node (node (lf 10256777044239291965446) (lf 1062934733606715404) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 7305793436785970806798) (lf 4094074909) (lf 4094074909)) (lf 8523604055) (lf 3473729)) (node (node (lf 2617548809) (lf 1062940781927301158) (lf 2617548809) (lf 2617548809)) (node (lf 127008023044231) (lf 891802891542118436) (lf 127008023044231) (lf 127008023044231)) (lf 16577781927) (lf 116558702215196))) (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (node (lf 401453) (lf 8559964864919107715080) (lf 401453) (lf 401453)) (node (lf 7583965261) (lf 8707836088069808390212) (lf 7583965261) (lf 7583965261)) (lf 16309182643)) (node (node (lf 783713206178758790) (lf 8855401042256591503444) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669463) (lf 6789068428839538032652) (lf 135802102669463) (lf 135802102669463)) (lf 123709622493385) (lf 3449251)) (node (node (lf 1302683) (lf 1062934733740933134) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 9076861015148939018260) (lf 4362592303) (lf 4362592303)) (lf 123709958095064) (lf 3490125)) (node (node (lf 7046832137) (lf 1130531061630828592) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 6789194543922755797030) (lf 57729259986953) (lf 57729259986953)) (lf 68727060930637) (lf 139648580960286))) (node (node (node (lf 73733) (lf 116558836432926) (lf 73733) (lf 73733)) (node (lf 3691421747) (lf 8560036922513145774088) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 9076861061328427384936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 1225005487863463944) (lf 792718755695558664) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362543157) (lf 6051198666989325418510) (lf 4362543157) (lf 4362543157)) (lf 1826971) (lf 3391773)) (node (node (lf 14966579343) (lf 137998776270870) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 8560117995003019984918) (lf 17114325167) (lf 17114325167)) (lf 7852597349) (lf 3375457)) (node (node (lf 90673421184014633310388236) (lf 1130512371275055172) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147913) (lf 1044926379995037734) (lf 128106595147913) (lf 128106595147913)) (lf 132507057823917) (lf 131953073193006)))) (node (node (node (node (lf 1138823) (lf 139650862661696) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486540) (lf 1062977065811017832) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 8707836077074692112432) (lf 59928551661581) (lf 59928551661581)) (lf 17114652847)) (node (node (lf 42333143932939) (lf 116560312827956) (lf 42333143932939) (lf 42333143932939)) (node (lf 103916265447573) (lf 8707745983091911983112) (lf 103916265447573) (lf 103916265447573)) (lf 65426780905495) (lf 2089211)) (node (node (lf 117110136348821) (lf 747682759690207244) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 6789149494732342476814) (lf 2056383) (lf 2056383)) (lf 15101304989) (lf 3457327)) (node (node (lf 3691372583) (lf 1130500274633703462) (lf 3691372583) (lf 3691372583)) (node (lf 125908377247941) (lf 8560081973902582349860) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1835104) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 6124958618387998687240) (lf 11745452199) (lf 11745452199)) (node (lf 12322848423588385046542) (lf 8707908139066776682552) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7583965233)) (node (node (lf 918828892453707914) (lf 9298077857433082495048) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 30239992635415) (lf 9076842994153359736840) (lf 30239992635415) (lf 30239992635415)) (lf 9076798002144061472918) (lf 8523751521)) (node (node (lf 100615985488007) (lf 1130493675953225742) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107741) (lf 9076689875064563744782) (lf 8389107741) (lf 8389107741)) (lf 8523603999) (lf 3227973)) (node (node (lf 7046832167) (lf 828759098861748272) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575462789254) (lf 9002902910864219226148) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132506789404873) (lf 138548935098396))) (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (node (lf 532529) (lf 7231862342004387381256) (lf 532529) (lf 532529)) (node (lf 16309199059) (lf 1062958370958999622) (lf 16309199059) (lf 16309199059)) (lf 68727329169461)) (node (node (lf 95668115988614) (lf 139653010145376) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015642742935) (lf 738667310071709708) (lf 105015642742935) (lf 105015642742935)) (lf 778333) (lf 3244301)) (node (node (lf 10478164998020038606868) (lf 747682760227078164) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 7305649325995941199894) (lf 4228309023) (lf 4228309023)) (lf 942183) (lf 3539279)) (node (node (lf 11745468587) (lf 1107982275759226928) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 8560081975002093977638) (lf 57730333745221) (lf 57730333745221)) (lf 110016824881924623630630988) (lf 105564659515436))) (node (node (node (lf 109960357789828) (lf 7084333445201925619756) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 7231916385199915925512) (lf 12282388627) (lf 12282388627)) (lf 119311307415701) (lf 13798732086116386390070)) (node (node (lf 1543675923) (lf 1130511267736879112) (lf 1543675923) (lf 1543675923)) (node (lf 12416630964) (lf 6789077437138304417806) (lf 12416630964) (lf 12416630964)) (lf 2056395) (lf 3522845)) (node (node (lf 15101075615) (lf 792723704772952100) (lf 15101075615) (lf 15101075615)) (node (lf 106115691389105) (lf 1107967979624726550) (lf 106115691389105) (lf 106115691389105)) (lf 7852564549) (lf 3178857)) (node (node (lf 97318390292621) (lf 1130533261996294212) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 9076843010646034153510) (lf 128107668906121) (lf 128107668906121)) (lf 139104127590605) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 131955086458956) (lf 1089541) (lf 1089541)) (node (lf 26941189316623) (lf 1130537662727225452) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 7305793459875714990136) (lf 112713566560397) (lf 112713566560397)) (lf 139654084739246)) (node (node (lf 42334217805837) (lf 105565330604086) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 7969885227341442498568) (lf 134702591025301) (lf 134702591025301)) (lf 119311441748119) (lf 114852565098911132447113276)) (node (node (lf 954862087049461892) (lf 828747552983023628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 8560081961807954444302) (lf 1400987) (lf 1400987)) (lf 16980353229) (lf 3424565)) (node (node (lf 127005875298439) (lf 1130511269750145062) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026937276696404100) (lf 7305739405685070168100) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1908967) (lf 3244417))) (node (node (node (lf 13221798021) (lf 138554572243056) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7305550239107557474312) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 8560181070686570725444) (lf 7583965261) (lf 7583965261)) (lf 132507057856689)) (node (node (lf 3154370575) (lf 138551887888456) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957927) (lf 6124958620587021942796) (lf 101717107957927) (lf 101717107957927)) (lf 53332287348809) (lf 8389533761)) (node (node (lf 819742003734659206) (lf 828747553117241358) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 9076770939857856561166) (lf 12685058221) (lf 12685058221)) (lf 17114587351) (lf 3211591)) (node (node (lf 3825606693) (lf 891809493645049904) (lf 3825606693) (lf 3825606693)) (node (lf 48933166964805) (lf 1062939679261327396) (lf 48933166964805) (lf 48933166964805)) (lf 128108541542600) (lf 98966650126366))) (node (node (node (lf 11208351879) (lf 95668115193886) (lf 11208351879) (lf 11208351879)) (node (lf 132503030849709) (lf 8560027915313891016712) (lf 132503030849709) (lf 132503030849709)) (node (lf 16309182611) (lf 8707908146763358076998) (lf 16309182611) (lf 16309182611)) (lf 139104664576181)) (node (node (lf 5435940877) (lf 698134917183275016) (lf 5435940877) (lf 5435940877)) (node (lf 9076653869361651925158) (lf 8707655913298387664908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 3490065)) (node (node (lf 12684861581) (lf 828747553519894548) (lf 12684861581) (lf 12684861581)) (node (lf 12953575607) (lf 8560036930209727168534) (lf 12953575607) (lf 12953575607)) (lf 1925349) (lf 3211609)) (node (node (lf 15772016811) (lf 101165472284728) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 828753596270444582) (lf 48933703852041) (lf 48933703852041)) (lf 139104396091627) (lf 131952938975276))) (node (node (node (lf 1138699) (lf 112161729380396) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 7231952413996934955016) (lf 1482805) (lf 1482805)) (lf 8117540287063797563540) (lf 140204310323415)) (node (node (lf 12013723795) (lf 972862740790706184) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 9076473702282449567758) (lf 499739) (lf 499739)) (lf 6510321741) (lf 3473695)) (node (node (lf 15033958558) (lf 891802896575283236) (lf 15033958558) (lf 15033958558)) (node (lf 12953559225) (lf 6789149506826970382372) (lf 12953559225) (lf 12953559225)) (lf 15638241477) (lf 3195245)) (node (node (lf 130303739125901) (lf 1062958374113345606) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262138234951729288) (lf 828759093828583472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9298240007368016167116) (lf 116560447045686)))) (node (node (node (node (lf 4630618117) (lf 117661971955796) (lf 4630618117) (lf 4630618117)) (node (lf 97318524510351) (lf 6051162634893771505672) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 7969885253729721565240) (lf 130305886822541) (lf 130305886822541)) (lf 62129722695761)) (node (node (lf 112711552835723) (lf 8855392024062220468288) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 972852292208951304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 119311441649815) (lf 1139548161054572732)) (node (node (lf 47832447049751) (lf 85221547048972) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 7969822180245194080270) (lf 4362575925) (lf 4362575925)) (lf 794719) (lf 3350935)) (node (node (lf 126456052375686) (lf 972868789379727398) (lf 126456052375686) (lf 126456052375686)) (node (lf 12027736550504451858438) (lf 7305793448880598712356) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 2023655) (lf 98966515908636))) (node (node (node (lf 4764803079) (lf 139654889193596) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688749) (lf 6789068426640514777096) (lf 62125695688749) (lf 62125695688749)) (node (lf 794705) (lf 1044942872669454404) (lf 794705) (lf 794705)) (lf 16443662547)) (node (node (lf 2080497675) (lf 123158993305676) (lf 2080497675) (lf 2080497675)) (node (lf 105015777091735) (lf 639588118269378572) (lf 105015777091735) (lf 105015777091735)) (lf 1549291054346960968) (lf 3162371)) (node (node (lf 963870386419851398) (lf 85221681266702) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091053) (lf 7305649324896429572116) (lf 16980091053) (lf 16980091053)) (lf 6510288977) (lf 3342663)) (node (node (lf 7046897701) (lf 972874286937866288) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874311) (lf 8707908128071660404772) (lf 57729796874311) (lf 57729796874311)) (lf 15906726091) (lf 116558836432926))) (node (node (node (lf 13356032135) (lf 7896026205547059920926) (lf 13356032135) (lf 13356032135)) (node (lf 131953275027628) (lf 6789149491433807593480) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327403610181) (lf 1108004263508508752) (lf 64327403610181) (lf 64327403610181)) (lf 134705544077493)) (node (node (lf 3288440841) (lf 738675560167014408) (lf 3288440841) (lf 3288440841)) (node (lf 9076653868811560468630) (lf 9076626823570268815372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810587) (lf 3162391)) (node (node (lf 10551960982613777399830) (lf 738675561106538518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 9076590800270807924758) (lf 12819292335) (lf 12819292335)) (lf 1990891) (lf 3359067)) (node (node (lf 59926672416805) (lf 1130531062167699512) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 8560172046994641551398) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639725) (lf 98967723868206))) (node (node (node (lf 9597722763) (lf 7896026214343152943150) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 8560117987306438590472) (lf 64324987297813) (lf 64324987297813)) (lf 9003002018649834291348) (lf 1144050111280365750)) (node (node (lf 1220629) (lf 1062934733338279944) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 7231862345302922264590) (lf 1564861) (lf 1564861)) (lf 8389369941) (lf 3211559)) (node (node (lf 125906229502117) (lf 90168208523300) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8560036937906308562980) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3195253)) (node (node (lf 103915728511117) (lf 127553751547984) (lf 103915728511117) (lf 103915728511117)) (node (lf 630859) (lf 7305793455477668479024) (lf 630859) (lf 630859)) (lf 9298226494919463764140) (lf 138550679928886))))) (node (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 138005219033168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 8560181059691454447664) (lf 59928820162629) (lf 59928820162629)) (lf 16175128751)) (node (node (lf 13624500363) (lf 131953073193006) (lf 13624500363) (lf 13624500363)) (node (lf 99517816152213) (lf 882780299124572168) (lf 99517816152213) (lf 99517816152213)) (lf 65426915254343) (lf 1024123)) (node (node (lf 117110136283283) (lf 698136016963354636) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 9002749776382260445198) (lf 1564851) (lf 1564851)) (lf 15101305045) (lf 3457325)) (node (node (lf 125356406513796) (lf 1062939682415673380) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111747322053) (lf 7305703376888051138596) (lf 117111747322053) (lf 117111747322053)) (lf 1892455) (lf 3309943))) (node (node (node (lf 11074084997) (lf 1753174) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 8559919828922833928200) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 1107986671322398776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584161873)) (node (node (lf 774704907278172292) (lf 138551351017536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 8707836055084459556872) (lf 31339772796967) (lf 31339772796967)) (lf 8191327264458147414166) (lf 8523849841)) (node (node (lf 100615985488019) (lf 1130533258238197772) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 882783597659455502) (lf 8389107765) (lf 8389107765)) (lf 6376054815) (lf 3547567)) (node (node (lf 7046750245) (lf 1130533259983028262) (lf 7046750245) (lf 7046750245)) (node (lf 126458200129735) (lf 7969885242734605287460) (lf 126458200129735) (lf 126458200129735)) (lf 15503777959) (lf 117658213859356))) (node (node (node (lf 4764917767) (lf 105563585773596) (lf 4764917767) (lf 4764917767)) (node (lf 4362477613) (lf 6125057697579801018376) (lf 4362477613) (lf 4362477613)) (node (lf 7584096337) (lf 8707908145663846449220) (lf 7584096337) (lf 7584096337)) (lf 9224480056519836713138)) (node (node (lf 86871016292486) (lf 131955623329876) (lf 86871016292486) (lf 86871016292486)) (node (lf 100617327796375) (lf 6493992581253686394892) (lf 100617327796375) (lf 100617327796375)) (lf 123159866687700) (lf 3482023)) (node (node (lf 1269907) (lf 1130533258372415502) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 6125057705276382412822) (lf 4362592287) (lf 4362592287)) (lf 876645) (lf 3539277)) (node (node (lf 7046897673) (lf 1062946279485440048) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852101) (lf 7231916401692590342182) (lf 48933703852101) (lf 48933703852101)) (lf 68727060930605) (lf 95669054717996))) (node (node (node (lf 598025) (lf 131951999451166) (lf 598025) (lf 598025)) (node (lf 12282405043) (lf 8707610875103090622472) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 9076897092324469669996) (lf 119311307530437) (lf 119311307530437)) (lf 1135041811574325428)) (node (node (lf 1225023082331226124) (lf 1130500272620437512) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 106115288719541) (lf 6789068429939049660430) (lf 106115288719541) (lf 106115288719541)) (lf 1728715) (lf 3440925)) (node (node (lf 8191210140077751713934) (lf 1130531059885998102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 9076626829067826954262) (lf 17114325151) (lf 17114325151)) (lf 7047258181) (lf 3408225)) (node (node (lf 90673421238059478307651596) (lf 107762542051396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906181) (lf 8560262118987189125158) (lf 128107668906181) (lf 128107668906181)) (lf 139104396091597) (lf 1425454)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 1130533264412213352) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 9002983982254581809200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139654084772070)) (node (node (lf 3020136461) (lf 131953475846196) (lf 3020136461) (lf 3020136461)) (node (lf 134702859493557) (lf 9002893888271801679880) (lf 134702859493557) (lf 134702859493557)) (lf 103367511432038939215151126) (lf 2056435)) (node (node (lf 810733704834072708) (lf 1130494775330652172) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 8560036925811680657422) (lf 1466539) (lf 1466539)) (lf 14832804045) (lf 3506479)) (node (node (lf 10847144912193109417990) (lf 828753601303609382) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964864197) (lf 8707655926492527198244) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7986798663) (lf 3416479))) (node (node (node (lf 13221601413) (lf 138553498501216) (lf 13221601413) (lf 13221601413)) (node (lf 11745452175) (lf 6493893499862860808200) (lf 11745452175) (lf 11745452175)) (node (lf 1504253957957566478) (lf 9076861034940148318264) (lf 1504253957957566478) (lf 1504253957957566478)) (lf 16175177961)) (node (node (lf 7527046286980775231620) (lf 7896161336625625464904) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 9076861008551869251592) (lf 34638307581975) (lf 34638307581975)) (lf 9076798001593970114710) (lf 8523751489)) (node (node (lf 118208171532423) (lf 1130494775464869902) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 972855590743834638) (lf 12953559221) (lf 12953559221)) (lf 15101321431) (lf 3260741)) (node (node (lf 3825524745) (lf 1130504673351368752) (lf 3825524745) (lf 3825524745)) (node (lf 126458200121478) (lf 9076689887159191650340) (lf 126458200121478) (lf 126458200121478)) (lf 132506789388489) (lf 139648446742556))) (node (node (node (lf 11208302727) (lf 94568603549726) (lf 11208302727) (lf 11208302727)) (node (lf 925745) (lf 7305649318299359805448) (lf 925745) (lf 925745)) (node (lf 14295916691) (lf 1098987168514834502) (lf 14295916691) (lf 14295916691)) (lf 13724936101522781798484)) (node (node (lf 783713206178758790) (lf 138554572243056) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 6789194529629104635916) (lf 135802505322663) (lf 135802505322663)) (lf 761931) (lf 3375377)) (node (node (lf 10478164998020038606860) (lf 1130494775867523092) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228243487) (lf 738672807629848598) (lf 4228243487) (lf 4228243487)) (lf 942187) (lf 3539285)) (node (node (lf 11611234443) (lf 1130538758212337712) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 8707655927592038826022) (lf 48933166948361) (lf 48933166948361)) (lf 110016382146554406048989228) (lf 112161729380396))) (node (node (node (lf 109960357789828) (lf 8265006130714777223212) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308953267) (lf 7305703361494888349704) (lf 16308953267) (lf 16308953267)) (lf 134704738771093) (lf 13798700558169410289718)) (node (node (lf 10134659219) (lf 1130512367248523272) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 7305586271203111387150) (lf 12886417590) (lf 12886417590)) (lf 1663131) (lf 3359007)) (node (node (lf 15101075613) (lf 1130500274499485732) (lf 15101075613) (lf 15101075613)) (node (lf 12953575609) (lf 9076770944255903072278) (lf 12953575609) (lf 12953575609)) (lf 6778560549) (lf 3211625)) (node (node (lf 130304007577771) (lf 138001997496390) (lf 130304007577771) (lf 130304007577771)) (node (lf 1044953874296258756) (lf 9076861025044543668262) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 139104127590573) (lf 1474612)))) (node (node (node (node (lf 1409359877) (lf 1671244) (lf 1409359877) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 1108015261108060268) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871693) (lf 882806687403638840) (lf 130305886871693) (lf 130305886871693)) (lf 139653682086062)) (node (node (lf 81000834017453136196747268) (lf 131953610063926) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702322458773) (lf 8560181037701221892104) (lf 134702322458773) (lf 134702322458773)) (lf 122610110881991) (lf 139104664527037)) (node (node (lf 954862087519248516) (lf 1130504670935449612) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 2056363) (lf 7231952417295469838350) (lf 2056363) (lf 2056363)) (lf 14832738461) (lf 3424567)) (node (node (lf 100067236438150) (lf 891803996086911014) (lf 100067236438150) (lf 100067236438150)) (node (lf 1026937276964839556) (lf 828752496758816804) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16577798375) (lf 86871887822876))) (node (node (node (lf 1105927) (lf 139654083887216) (lf 1105927) (lf 1105927)) (node (lf 3288719405) (lf 639585919246123016) (lf 3288719405) (lf 3288719405)) (node (lf 663629) (lf 8707755023276515573828) (lf 663629) (lf 663629)) (lf 132506990739632)) (node (node (lf 253967) (lf 139651399532616) (lf 253967) (lf 253967)) (node (lf 101717107957911) (lf 6493893502061884063756) (lf 101717107957911) (lf 101717107957911)) (lf 12691792317210438565960) (lf 8389402689)) (node (node (lf 963857191810515078) (lf 1130504671069667342) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12685058205) (lf 9076861011850404134926) (lf 12685058205) (lf 12685058205)) (lf 14967038111) (lf 3227975)) (node (node (lf 3288637449) (lf 1130512369932877872) (lf 3288637449) (lf 3288637449)) (node (lf 57729259987013) (lf 1098968476817162276) (lf 57729259987013) (lf 57729259987013)) (lf 131957033582792) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 9297942726354516951070) (lf 13355835527) (lf 13355835527)) (node (lf 132504104607919) (lf 8707601867903835865096) (lf 132504104607919) (lf 132504104607919)) (node (lf 1089988771796639890) (lf 9076861042636729712710) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 139104664461525)) (node (node (lf 3288457225) (lf 1130480481410842632) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925142) (lf 7231952416195958210572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 3522833)) (node (node (lf 14832345229) (lf 1130504671472320532) (lf 14832345229) (lf 14832345229)) (node (lf 12953575599) (lf 6789194535126662774806) (lf 12953575599) (lf 12953575599)) (lf 1990885) (lf 3277145)) (node (node (lf 1053937981860438154) (lf 138001057972280) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874249) (lf 7969822193439333613606) (lf 57729796874249) (lf 57729796874249)) (lf 132507057873101) (lf 1409068))) (node (node (node (lf 1006739467) (lf 131952938975276) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 7305739390291907379208) (lf 31339638464533) (lf 31339638464533)) (lf 9003002018649834406036) (lf 140204310323383)) (node (node (lf 14161207443) (lf 1130522262853320712) (lf 14161207443) (lf 14161207443)) (node (lf 1007677) (lf 6125057700878335901710) (lf 1007677) (lf 1007677)) (lf 8389402717) (lf 3490079)) (node (node (lf 15033958556) (lf 1130512369127571492) (lf 15033958556) (lf 15033958556)) (node (lf 12953559217) (lf 7305658340891777351716) (lf 12953559217) (lf 12953559217)) (lf 15638241445) (lf 3244397)) (node (node (lf 103915728511141) (lf 1130533262130511942) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044953874296258696) (lf 8560118009296671146032) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 9298240007368016167084) (lf 117659958689846)))) (node (node (node (node (lf 4630683653) (lf 123159530176596) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 6124949611188743929864) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 8560181064089500958776) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129722695729)) (node (node (lf 95118293049477) (lf 116561118134336) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1044909887320621064) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804250415255) (lf 1139548160517701820)) (node (node (lf 10256632915856606773254) (lf 137998105182220) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 8560117990604973473806) (lf 4362575917) (lf 4362575917)) (lf 8523620447) (lf 3375425)) (node (node (lf 1035927981531652230) (lf 1130522264866586662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023060679) (lf 882795692287361060) (lf 127008023060679) (lf 127008023060679)) (lf 1892551) (lf 100066027552796))) (node (node (node (lf 1543626759) (lf 86871887822876) (lf 1543626759) (lf 1543626759)) (node (lf 401455) (lf 6789077433839769534472) (lf 401455) (lf 401455)) (node (lf 925777) (lf 1062957271447371844) (lf 925777) (lf 925777)) (lf 16443662515)) (node (node (lf 3154370575) (lf 131955086458956) (lf 3154370575) (lf 3154370575)) (node (lf 135802505339063) (lf 8559928838321111941132) (lf 135802505339063) (lf 135802505339063)) (lf 123709622509781) (lf 3195139)) (node (node (lf 237595) (lf 137998239399950) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 738671708118220820) (lf 16980091037) (lf 16980091037)) (lf 12986944728738600517712) (lf 3375437)) (node (node (lf 7046733833) (lf 972874284790382640) (lf 7046733833) (lf 7046733833)) (node (lf 44535120453641) (lf 9003056033251550101540) (lf 44535120453641) (lf 44535120453641)) (lf 1925323) (lf 131951999451166))) (node (node (node (lf 7305658333200028598407) (lf 100066161770526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1080969475564880044) (lf 7305658325498614562824) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48933972254741) (lf 1062977062656868432) (lf 48933972254741) (lf 48933972254741)) (lf 1135041812513980628)) (node (node (lf 5435924489) (lf 1130493675550572552) (lf 5435924489) (lf 5435924489)) (node (lf 35737953558581) (lf 972854491232206860) (lf 35737953558581) (lf 35737953558581)) (lf 1827027) (lf 3277079)) (node (node (lf 10551960982613777399822) (lf 747682760361295894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 7305739397988488773654) (lf 12819292319) (lf 12819292319)) (lf 133056612319460) (lf 3473755)) (node (node (lf 59926672416781) (lf 1062950677531951160) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 8707745999584586399782) (lf 110514274869385) (lf 110514274869385)) (lf 130307900154029) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 7822284274044454305838) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 8707691939896383438856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1761367) (lf 1144050111280234678)) (node (node (lf 46732801187861) (lf 1130533257969762312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 7305649321597894688782) (lf 1548467) (lf 1548467)) (lf 6241820701) (lf 3309863)) (node (node (lf 125905692565637) (lf 137999715794980) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565911115726917) (lf 8707610890496253411364) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16443547845) (lf 3277173)) (node (node (lf 130304812916909) (lf 138004279394384) (lf 130304812916909) (lf 130304812916909)) (node (lf 15772262603) (lf 882802289357127728) (lf 15772262603) (lf 15772262603)) (lf 9298240007367613317292) (lf 109964048269376))))))
set_option maxRecDepth 524288 in
private def p23641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x335a6b5c45908da0e145cf40cf9ad62de205ec11f000a056c03a80bd019e2c026b5c59b033935a61f383949acb0544015840e9abb163c243839c97c3089466940ab81562ed401b8d5d14a20144026804f174a2d3c5f08d651acf0ec40394d6580e60fa45d88489073a1cec3b187731ac7186c2d54d6187d201ca6aec97f12f6071c0e281b31aba2e5a6afc151000e003c6abc46d022102ae0558d57172e29444bf897b038a06cc6aecb8916f20de402a8b0101a20bbc566819105760ad412d8d5b83fa07b418d4d57838e2942055cb9f0156007c00e8b3f1aae2b326acc007001e11bc14a81149aaf013c5bc8051174a0edc0258b0117c200dc003800f001a05440548111080a11641bf87310ec61bfc05c818f036206b41528b971712046e1bc82ee81572e7c0288ba5076e012c580804f16f201345a78be1176a00dc0d881ad172e2e2408d80ab159935562ce86809aa71d8c37f4d498e7635242d5415789c2107a08dc077081a0e0c39887290ec61e2c37f86bd0e6600141ce811b0172063a055c379009e2de45cf8051174a0edc0268b4f17c200dc0558bb9056234cc0aac73b0ec61bfc3b9818f0b56084c30c8260815701442d4807307de0de4025804d173e2ed4003800d12fe25ec17882ef04ce0afc6a9817702ea055c0aa8167063613840f6841f0155354e0288ba5076e013c5f0804b009a001c006897f12f615040b3861b02e216ac0aa876f06361e340f6872b015610141c14d51840202ac202841d173e00641c14d4f800e00342b18d4e9a9b08046a64d4f976a159c1008b9f1a9b10740554d4b8aba185a24ac499092a13c26a4c7630ee5351e678876c9a8b0b145dc4d438ada11741c244ad87be33da255c4ab09be12b26a0c05d194934fe22f83849a6f34cc69b81229a7b15fc2358cf89a7705446874d3986f205c269bcd250e7134d6244880e9a67163c698c48d07390b6e2d1805107590b6616c830705b534be2b985b49a5b00fc03b80049a57197c13585fe9a53002c00381349a4f001c09b4d258ef21b7a691c3ed00e50a8e02b83aa853f0a8c17f829e8ea301743a84d2189360e9a333c4db09aa0d84352413d804601a400680aa827304f4007813885cb0b943f74663805a06022ffc6670aae198a2fdc5ff0aaa17ea68fc50908511c1e3bd87069a3b072c10c4d1b8b06062268cc07d014d345e15f82b906353456077813697c3162c2c68be09a2703bc08a4789821a0a72341c07d015519fe33f855b0d05067e2d2819e8e2f1e2438b4d11841208440e780a89a1f01f40544d0d8292050c054444d889a191a3bec7350f1a1df2685c07d018d34260e780129a0f01241ce477f8ef21dfa682c2670635340e01981109a0316842af4cff81ee125422b4cfd8b42013c0cd4ccb801e332a67dc3d7077a23ba4adc1cd046509de4f1827712b533e61f48cf780520e5267ac5950b6133ce3c586bc99e31e2c3994cef89ba13bc2104ced809a01aa31ec68f0c7933ae2b383c9070533a630881cd063507be0f7831a8c7b18f4278465b8cb61a72207c0ef022102c61fe84f5081d02b605680090161339e22180e68cf31a3429a86790d4923260a0834f017e057a379c6570ca6157a34fc68d06b614c4352859d0666142c34f86c58b76338a247c48f0d8a1bca418c8c90d4e20c2417c82b105e1ad44024ce58a2a1a7a671c68b0d3a1a7c31d85790abd044e089800b022d33860138cdf8b023376149818680e701cc003807099b7013403846c1800a1b0435f4caf8b7e100a251c05b094500060008cae8947128c64d4cd98aea0e3a66bc2c1033933562d3819a99a7166c0cd4cd18ae616c2667c161199b04dc665c011018d33260ba850d02e1331e137831a998b143c2124cc384ce0b5265fc161197e0312660c033022932fe0088136997b00d40094cbb889613c2361c6c30f0132e62c18035072532de36083af0eaa11fc25c4cb582c2032a659c63b0d0132c62cc83aa995303c418d422182c232a2044c1490111086e110821b063532be25c871507091d5e3bc8756995b0214063488d84f6223264ec35706f51bbe64e86ee99571b1c37a4ca9818e004409a4ca78b76183a652c5a70755328e2d2819c994303bc09a4c9f8f7205ac3d047498e9232763c987649937168c1d74c9982da05bc3cb4c8b8b4e0eba3c2cc8b0f891b363c286cc992f1e4c3a447778f0a1dda64ac63b0cbd324e28484208f2b1e143ca4c918a160ce4647c68b0d3d32363c6872a8ea3169c0ce474b8daa1d9a363c6c70e951c163c787048d8b1b143a84c8b82d21eba644c33119091c56395878d0ea91b9e38a87890dcd321e395878d0edd1e460a28149018d17de2dd85f68b73167430745b78b6e154c2dc46eb8ab6157430746d78aa6155430746cb8dd61e42267c4cf0dae10bc365874c990b07341064c83880213c2640c68b067a17cc3504c7f8012031a159c343056531f605987218d8e1b4c07346e58e421b563c786e48d931b2436a47138f1e1c4a63dc26718f3073419a831a8567099415946158afe0e52309c78b0df5033630985590c29032e065800d01991c4636587108e1b1dec386470b8f261c2a63bc0ef002531d6225847698e7012c0634c718f261bba37bc7690ded1bae36486ea98df04fc047814f18db039c635c6e50f1e1b42634c3ff083d10ee21d8433117d) (ReplayFast.packedGroup 6 0x1a0406882b9057e2b346ad88b186f2098a36cc97f0b6a34bc2b88bb7176a1a4c22e88b51162144434c421587c206ac6da8b88819f01745bc805114a206bc5cb406580c600dc5d98ba5019e0194026804f169e2de42c982151a462ec4244839d0e761d8c37f837905de0a940c782131b6508560278b7900962c045c48215006e01345a78593000e00346918bb109120e7439a873b0f1a1d8c39586d90dfe063c15282b105da2ee413a85971b422e7c69d8b3f052a2edc6a1845d0ada00741bf8acd080a36c269dc0ed08be007c0814d379b2a33e45cf4ccd843e0c6a032cbb300ca018a237c5590b61019603280531602294406780d71a7508761528dad05ce063c109825a80cb2d3c5d2846f16f2164c52880cf006e08745dc8d3305621cec0d5876317121bfc0c7821300c908760678a5108de2de402f897f12f606ac5c4837905e20bbc15f82b91b66030c10e8171066e0c6a446c63b0cf51b860ad80ca88df294406780551602035c5c4837905de064403240cf974a033c0278b790b262e5c0268b4f0552012c58080371a462ec4244839d0e761ce43b187790dfe1b7c0c780b50249033e5cb8a51019e367a234c15102220e1c05440cf974a294406780551602166c06b8da70c662e22067cb97019e01646cf40cf972e06bc5bc80551602166c5a78007001e00344bd80cf01ae03445c48acd02a2357c08781110152029c234846f03fa080414d841f060e099c270819902ce094c0b842c99b2a35aa067c05516022e5c01b8b3f01da035c0688b89159a033c4bf897b0b3618cc112826104ba06641bb81ed0591163e2dd855e88f3157430840cf9772023624682ab1a6d01c62b684630709018e5d9806314a211f40318a5117662e940678d2300e201a45d883eb001600540128023173e2cfc566845f011a35b46a28b790092164c370839d17121cd43c6872b07020e142068561176a18d467a408d80c629445d980cf00e20fac5cf8d230119033e5d28b97019e2d3c038806907da0fac0128bb1173e2cfc22f858f16f201242c986e1111a2e242438bb908f2165c2b98d868dc3164c02480090016008c56680d3160205840628135199a084c1528d530e75033e023807100d2033c1f683eb004a2ec45cf8b3f09121b82446c39d0eb31ccc3c58753097111e65d88b9f167e117c5cb8bb7053e11e4446458f8b36067415282d11772163c2438548819f0a9415480ce88fb16641f283aa88f311e426b847c8a93117c00f84b90eaa1d643c687630e561e1c1c285490cdd36f6012806a8eb736f4370c0ed08be048c25c86e10e3a1d6a6a2c47f090e351409d408d9762018c5288ba5169e011c2448dc30b260e7439a878d0e561afc36c8069002a00940118b3f159a03b422f8005020202341c04dc3974a2ec45a7848917662de42cd819d058612ac4134d539aa6063a6e0c5970b6136fe18782329b7b2cfc6ddc02500d136e62d886030abd36de01180689b5f0c041194da187d636426cbc01f08be03b41c281230e522f863c586dc80c72ecc5f0859900c615846c98d970b61367e0d78b789b3b00bc6ce4d9588da11bc6ca8b9e9b37127c162813897c32f845bc81af172e2e946cd8d3b97120de417782f112fe25ec032835d18f634ea5f0cba517c2366e01e81c10356035c06e8b9716f22c04566859b19ae06745a782c31b3e2ee26c4c3791b1205440b882f105de0d7c2c8c28d05060c6a1bacb0101a22b32031c063159a03740688da117122c045bc81af172e0de41148db280cb0de46d9406380ca018c1ba8b79035e06ac5cb8b891b3636bc6db8bb116f22ee42c88d93173e0de417782a51b66084c0c786fd0f1a1cac1c284591a86117c5db8b3f02a20a540894db787c236d631985b69b6718cc1304db182a202a26d7c37516f206ac5c481af172e25fc4bd83790c66098c1778dad85720afc6ad4d8b8452362a6d5c2a505dd366e1ba80631b362e926d3c5b10b6e15d41f84d9b96f206ac5c481af172e0de44bf897b05e20bbc1338da71b560af46cd4dab97720a945a782dd091a34cc1af873902e21de40a886df167e36a607681229b4f06bc5cb82ef05e2099c0d58b8912fe25ec15f8d9b9ab634ee319826286eb2f842cd819d054a066c1ae806312fe25ec0e0824d01ae2e5c5808cd705860ad403e822b169e2ee418d83751b3e2e946d38bb11a76122c394878b0dba048c07580ed1b36004a6d3c3e10ffd367e2cd819d054a367c24687390ef21b7c092815b1a1536960a881709b4705840634da181ba03445c48b011ae3088c6694d3b8b322ec469d8d70999b0e7423f8ccc9b3f34cc5a781611a15367620e83928837106c20a84f09b3700ac59f4d3b803203745668383070a101422f8b3f0056035c69d8b009b330a9408d4d97973e15ac3178bb49b2b15b45db476b8c7e0c6a164c2c9059e0c6a34bc5951b2915463c6876b0aa107be2fa85f90d2e07ba6cac5710c5e16c2361c6c30e611e0e3c587829b2716641ee8d918aea16d26c7c0331a25363623882950cc9362e03e80c89b1300ac0a8807f03da029a6c3c6330b6136162aa86109b072b34015815102212f865f08b889b0316ec2fc4d7f8ae216c26bec2c3033935ee00c83849af316ec3084d778c5e16543084d758daa1bc26b9c1d5063535c65cf83dd075535be00c8d429ad300cc6b44d6d8b36)) (q (ReplayFast.packedGroup 6 0x25ec164881107de07bc1b68b4f09120e74413873b0e6612ac3b1878b1aa61dcc0d68753176e2e2425c856508b216ac0348619001e04541bc828305de098c13082bf18f107be0f7806285932de4001804f1b76023205ec003011a2e946b380bc83df06c45cb41558802109205ec0bd00060094031858b03de2de41648b9706da2d3c1c28b8900d2012c580837905de0bc41528267051a05544bf897b1a6602e45dc87e7057e33321c2c1ad00c50db600182bd804a046a10ac2b5063507be001804f1b7502f600180630ac2159c69b408d80c62e9405e83c1096208545bc808d167e162c2d4881107de07bc5a78489073a1ce43bc81ad0dbe2e246cc8da883df000c014811b809a01a205ec0031ace02f2081c04b00d2002406440bd800602345d8821516f22cfc5d2806302362d3c0768811035a0fa45c48b9f0ace007c0f780bd176e118c1c2872f0ef21b6c081827506f20bc20f7c063035a2e24076858b073a1ce43bc86df1b32048a05ec003176220441f48b9f003e018c2b380ed0b1612345dc863b03de0a9405e85ab0c362ed42ce85790b1d02f6031858b00061dbc3b6878d0f161afc36e86fb000a047c0c780bb042602f40258b0083df11fc2ce8cb282372e9459f808d0006018c2c5811b176e159415b8b9f003e118c1c287290f161ccc1ce847f1b060a9416281ef17710ade01483e919d907be31c85650b16007c23183850e621d8c3b987810f0e16ac32786a70cd9046e5d2808d042a2de400180630b1634f44088b9f035a159c5c4811b0b5607bc4138499093e130c41682b70d72202215bc97f06da1a94356883a83df018c0018d3d173e159c5d2858b011a08545bc811b0b562cfc0d68b8908fe360c15282bd056e32fc30c801f00c6159c001897f12f61bf43c6872b070610143708acd081a2ed42bc85bb03dd360e0268ca28237018c0d68b890b161db43c586fb0e660e7423f811b054a32fe0c782130006013465f80b91601333e0278d9e842b000c0278ba500c6333c1d883b70429333e0468b3f174a000c0278d431772333c5a780ed1b45333e001804f1b4d328e09d800b00d131fe2ce858e94a3013c034408d811a2e5c0318d8900c6000c5d283b7173e00a41d88373809e01ba046cb9700c636240468373169d1b866ad813c85a30b44651437386e62e24001804d0d8308941bac5a103350dce03181c3172d02ae0268cce811b2e5c59f8ba5000603b40468bb905922de402780ab02a50b260d88062815716940554153972e018c092c1c31711033e63f806880771b0439a400380c629440e38b97000600f401d8ba48007294403181b316f2000c02e80cf1712169c055c2250335000e001806314a2054c0d98b79038e2e5c0678b89015601642558225101d02ae0318a5103662de40e38b971a86369c255400380c629440d98b79038e2e5c1b98063174a162c52883c502a611fc1ce87350f1a1cac0558063174a162c52883c502a611fc1ce87390ef21b7c0d98b79024a000c6d0412594a2018c1ba8b3f174a162c1e2815308fe0e7439c87790dbe1cd43c6872b03662de40678b89059236340758125160203446c1412588fe088c0cb82a50dc20492055c06314a206cc0558b7886eb294403181b316f2071c5cb837506e70dcc5a74da78b42335a1baca5100c62e942c583c502a611fc1ce87350f1a1cac0d98b7901da3634055c00700aa02ac1ba4d8d80c62e942c58a51078a054c23f839d0e721de436f8123054a06cc6cf8b7882a7018c52881b316f2071c5cb815306e70b0402c8d9e82a7018c5288ba5078a16a45a7837302a5330616182ee86e7018c5a78da7167e29440e38b971b1a003c5d281b316f2033c5c4897f12f60dcc2368cc105060a3410d8dad101f0b0c2d2819886e729440318b4f174a0f142d483f3101e0dcc2468bb89b1b36c45a741539b1a2ec208bc28d02a6045a6d8ca5100c6071c5cb8ba503662de46a18dad977212344134da7974a369c6d68373177136b60318a5103662de402a8b01000e0f1469987350f1a034439580ab15990dce0318a5103662de40e38b97019e2e244bf897b06e5369e52880ed00c62e941e281b316f2071c5cb8d431772368e699848d0e721de436f8da182460a946cfc5a1033934862d18d209a7f159c69f4d958dca0daa6c6c3f71a69354610082629a9f0ce418d43738586169434081990c86086c1b982ee8157033c5c48a5100c600346a78d51015536260d88b789b0f12241ce40cf819e29426bec2c30ea100ee01d803916f22d3c6b5c2c10ea135a602b83ae9aa718ec2bf8d8c9a8716946be4c8b870e131a0fac1f506352ece02e8c8a8db31a4c46740cf838a018e5d980cf0b32018c1d886d91aa6294236cc6d91766033c2cc80630762350c5bc4d5f8a1e11da6a9c051075535161d883aa9a8701741d545b38b2a18cc2d940cf819e29446b38062819f2ecc067859b16f21b666a186d88eeb1e343ba456d8ada118c3284d439766018c1d88db48db306ac5c440658aea0192067cba51766018c1dc8b9f0aea033a15cc0091b4508565cf802900d5033e1d885b480cb11b46b440639766018c03280cf00ae2c040288a5100b62d3c02e8b790b3200dc10a8bb103562e246c98b9f0db20e8415c8bb90562122c6c3897f12f615846cb80d1167e362456642b98c6625fc4bd85b10aae) (q (ReplayFast.packedGroup 6 0x2acc1578ae915ee01cc3b48aff0b2600141d8862d09120e7439b873d0f2a02f411f824d031e0a941588b090cfe1a8c29e86ba8ec72c0c1f687628d4b1674352476995f20f943b1c1ad16091cee000842b002a000439d80db170d1cce36b8cf4843b12245a34041880e33aa00ac0730762000402083ed07ca0fac10e8af716062bfc57e8005002a2ba42448826802b164c02682af02362acc0058015004a102409d8ae5054a117c1c087290c26063c10985950c6618446bc826104ba17041bb820e8e4f18cc67a47198ae6370210ec07300820fb400080b7087a10fc21b86330f7e20544158533023f14242a2404180e60ec4000873b023e0104495892d15ee2c145818aff0e320fa40028afd0ace1ccc35e8ab3055e1c9c574876d0c2633c40d88d3315f62c241bc82ef043a0bc23a0c3610635010608f873b00e600043a083ef085601023b0c63104c51d7e0a5875d8a7605ca020c3b117522ddc5ce858d008206c42b38b9506f203545658db70e4e1dbc3b68775191a184c6d5818f0426096c13081d9040218645d584070ba633ac349801f175a356459e474187d210ac5d3411f8e7601cc1d8800109620fbc014811f15ee2bfc38c800502362ba4244839d0e721d5c21e84ba8df71d5c39c44699aba121c3a0411f8e76000408f842b16ed047e039873b09620fbc0008719023e10ac5d4411f808200a403983b1000201a4006800f009a10ac5a680d5087a02dc56584691a9a03b45d587430eda1dc45f087570242047c25e86fb054a11842ce8cb317591d6e285811688d32b2c2348b3c8e8b158c30e8d488e87158c30e85aa8e831ce43ab84ba8e77014403d4733991a1dbc393473182a2044a395c509083d041e08380fa8d7b007435e47278c4e16aa38ecb8b09162e4a38dc2fd05b91c662c6859317511c062cb85b48c9f00a432746ff84d203ea26fc4df0a891a863508b9b16ea06b45c146fd809e1b0237dc48909162eba37cc4710c291bb602883a88dd71a0433d835f0dc314e408046df8802022236ec97512ee13c236dc0db01aa2b1a369c6c115f11afe0408415195d1af62048cea8d4b1bac33d46a18d422e340d48b7c8d4306c40e18b72875b169c1d6469d865231ba34dc3c31a69088602982208d33012c034465b8d16196a058c43301611a5664c8c9e829b04fc0a6415f8282057a33cc6870d29053e09f814e85670b7c159415d82820572323c3cd0d7d163e39386f88a931c9c37644d38ed21d1225cc77b0e8512163bd86d285a31e3c16844838f1e1d0216dc79305b511363b084d285f71d7c26942db8eba134a168c71905f50ae62cf83a6855f01346db42ad8d1e1132115c68b19c9084629588c88417016466b40fb828e03ea0f7c68f0c8d059e34686a482b3050c0ac41538d161a72092c68b0d35045e3458698820305140b340bb8d161a82046c05905a101e602c8d6c80c701546b8404386c219e201fc51519010016021804915ed000e187830905a900060028ba5011a000c000804d00862c0415c8068800b1b7c001803f00060f8c5d8800516f2169c03183df173e0ec4000804d167e117c35f8cb70e55001603c800109462ee4031858d000a000c1ef8b9f07c62ec41d8804d167e152423f807b8b3e0eba002c005167e01e6001803f857a0002002c2a500020ec400183e317620f7c5cf8063009a117c35f872b0f1a1d5425c847f194500060318001172e000c0028b4f00f200fc5808047174a169c092804f0446066a03cc00100060014027808d02a6169c6a2406f84160c041084001800600140278001176201e4037808c80f3000c0008bb1000a013c5a78047174a01be2d383e3075500060318b4f00de00fc58080050006013c0238ba50b4e066c4bf897b0ea20ad415d822b06360a941418bb909160eac1d883df00f22e7c59f85670002009422c811680f3018c2c4800307620f7c2a48b9e80df0014001804f011a1d44152828317722d3c245806f07620f7c3ad8b9e800b000c5a78b7903de001459f8025008a023403ac05100d10016022808d00060b6c1ef8b9f0762163c5d880630b1a25f44bc80ed08be1afc00f87310e521cac39787630f161e343bc86ff0d7a1b743aa86db000a34ec0808075160201ec03c82ad031e02ec08f42ad864a0ab415782fb0e361c9c3b084b9097a121424184f909a501d6022808d00060b6c1ef8b9f01da007c031858f17620ec435f87290f161af400280750dba1cc43b186ff00a21634370818f023e084c0ad80c48dc30114046800305b60f7c5cf858f1762018c1d886bf0e5e1de436d8d3b04ea0a9437081ad17111b861bc82e885b7000c022808d00a20b6c1588bb90b460eaa16dc0450b1e2ec4037c08d05b6000c02880631b7a01bc59f8029173e159c1e68d968b1f000c022858e8dbf01cc00142db85b6000a327c05100d507be0f78b7882a7018c5cb81531b110b6e23f848b05b62ee20a9c003011a01440a98b9f00520f7c037415382a602342d3800300a2066c111864f17622c045a7800300d2000c0318015004a008c59f8acd01da34fc6968cf30e511afe00f8d3e821f043c336c011014d193e001858f811a0f8c03944998b3e0eaa1c2c57b1b390db61308c7904c50b261308263057f0d7463d4283809e350a05ec71d0e0102360318ba5017a2ec41e08003011a00942c585a912fe) (ReplayFast.packedGroup 6 0x9c47246478c8e26d42d384b109ca13ac6a184a9075d191e4b084b11386050c27284eb0732162c1e084890ec6129c39a8c8d0c8e239434d87a707ea0e2c04888128c8f00a401289b10c8e25423d1c1dd138624440a28d4f121626d42c587a311ca00a401389b112da0edc0de81a7135a262c4dc82830d7a36044e6872912c233c40238d309217244448589198f462392485cd4f137a07744e1802707c625b40d38ca513151e8e06f89b883c325b40d3898a83bb1a5c03c41db87ce16d203cc315060608346a781db138e24440ee89b1006a00a44b688e500f206fc0d289c3131615d41f3897a80f300a447289bd006a25b40f084e509d606fc0dd81a5138626b44c58d4300f227342548d8912c107760ed8911138e13bc26e837d081a109c0ee8143011e1e8a0eec4dd09de0df421381db1222271c1818315041a07720edc1db124a1e44069894483b70c0c18a820d1a9e242c0ed891901c223c248cc1db123200a407089e6923313742778029084e077c0ee41db89de137446a8029004e109c0ed89190f9d242e06e81c5124216544908303062a08340d581b7038224344858d87033615dc6c64d97836e260a6c6c55d1b71362624587d29b0f0c44275890b124224542bb859b1a86157c0c181ee9b030b046944d71807236a20eec40d0f9d076e0ed81dd1249076e0ed81df130d35b60d288e4923335b42058407123135b648e840d13cd35666ac81a1036e23826acc969035623726a9cd53037206b44b44d53930606844d04d4f828e052400941dd83ba242a32dc5110672196a3acc4870eb235726a6c5a700ba1e320c1c2930305352604a814e972f175c2f1855e8e4710cc27a8095029e2e5c69d47178e2e1c8a6a2c6911a7f16fc2784d3d825204bc00944cb895612bc22584ca9a7713d42084d378bc217542af4d358caa19642af4d2d8ab6154c3324cf387f20fc42cc83ae99db13e467240e9848a019c0744ceb8afe1be41ca8ce7814205620f4c4e709c212a20f2c1e905e60792672c329011e053a66bcc3d153e0ee46254cbf87660f2c53b4c2f867e054a5dec519185d2dfe18f8239197d295e52b8bbd03662dfa666c53502cd32fe0e581e6996f112416d4ca38a16323a640c333191d31ee26b84a898ef01540cb4c6f8afa0612388c2190e2210ba633c64108ad319632180f08def1bdc10c470f8afa060a37bc6f70e1d318e385821898c316042be80ba98af072c11e81e6985f0cfc647441187fa1042609c5791b012fbe2f285d90abd2eb619e8bac978713842124bb98af60e525d6c50b17592ede2d08198976b06945e6474f8a921d3a5d8c2070afa061a5d7c3fd085d2eb62f48c8e975732ac2174ba78b3a19ea5d2c5a3074d2e7e1508b9d861e0822268c4d1082111e66aa859d08f11d362cd81988e231c443a64b9789721ba25c4c40309e12de625c841096e300c40c04b4f8aee060a5a6c1830302154c003819a9697016c1d44b47812602d411d815f19ce121437a4b4580a631da59fc6650cbe099c6a740f181e209ca59ecafd06352cde1b3853902cd2abe298816692ef015c24c403b92ee00ec55786d317de069459b8bc28da701543694b3780762abc0d981ab18ca304c2bb8726961320cc41c86a710752c0e2ad84789603160c01a818495ff00b40c2497780762abc4bb8bef15fe06cc6324ae58b062b9257fc97717de00ec5578aff034a2f0a57fc57715fe1c9c6094aff92ee2fbc01d81ab155d28662bb8cf48c7f0c6c31f82728f1b160c01a878c942f00bc1c849798b0600d41cb497780762abc59b897701ae304a4bbc5a100762abc50c8a17044a066c0cc800d000e25dc3198c65038e06fc6178bc305760ad44bc831b03d62bf62e081d692ef08942d08d85044a16840cd8007033200ec5578a19142e33d463281c7037e30bc5e182bb056a25da574c55d0aaa199214bc031052e1e52572c0350729125e24b849109e11be601986f895c70a440c34acd80b632c22b7c56f07052b2e13382d692ff05840298d0a92fb15dc2da497b8b3616d24bcc1f7051606024bbc187030a0a2c0f5831a92eb14ec0bb42038516080a496c577125716542da482b804e06123cac581030d1dee02784288e7715dc0c242038406060201dc77b18ae014401d873a8ef71dec01d8ae30f27008c34c478f89120eec1ce406b804e01aa01dc03b18260384630478d833a066c0c382bf03091e062c181868ef30c24106403b80761bf45f747738b06061201dc773166e00ec632807307ca1de226cc1f9030911f6028847c80771e346318d670f022d142c681b1034e30bc5e18ce1004e319c23084d918ae046c5b8876309121d6200dc0ed00ee006c01d44d980a2136201dc03b0ec51e363b98b3700e60f8c3bcc77918ad1e2e01381808f0300945288bef0f02315c028806b07ca13646324787841e096a3c0c7730ef72cdc3bcc42b18c11dce02580690096002411480c88ee3012c21447698022045239dcdb715c513660d38bc30853009c03444238846136421446d384620dd2002c73b000a013c000806900462acc07086d28ec7011c6c3473b800a013c0008db70e751cf62448b4a8e771bf436d473786aa0dea35dc267053114f62d2819a856307542af40bd891619ba03fc76f0b5500562e0807f03ad001603980150e762bdc57c87630e76005457c800101c2)))) (q (q (ReplayFast.packedGroup 6 0x59a4aec31f048e0daa4aac38f0a2e33aa370c5030dc1123e247815c929b092c34e44fb87fa13ec2264941866a2e7414d493d8a0a053a49ac3fb083124c62438af292331114073419f80aa067a48ac5f30455242e29d81748dc302440a744198a56059c1a08bab02bd0bee1b386e0854f0a9c10b42f78826106427842f585ee0bd417d48fd91fa242c0e281b31615242e58a81ab161d23f65168a2f035a28e246eca2d034228aa457caf916160694517485d828e052436e481d893619fa3fbc5bb0b3e183a39ac00707551b7601680128c8f139418581668b67018c2d986970c8e243436e8045026a017434b86470dba011409a890d00aa1cd40e2894113e210ac4fe47358d2e191c48686dd008a04d402a89b5126210ac4dc46dd8dba270c0df896c8dbb07146cb46478d2e006c43e88e511f2011432346c38d86071c0e289ac8d871cd44e14045805a011234dcd59131635b44b645b388de018a0f0c035124901b60f0806d0b65078647481e111f111be00d84ef09ba1dcc34d857d124a07ec0168035084211bc361820488df18d4237894c840b081447c88e1036223a2361c69b124a001c360469b8ee6006c2b686c311d2078434d88f88d87006c3b9856d0d861a6c2d946c380361dcc2b6806d0d3715c431a869a8adb1b7446e88e1034623a21f2c03312310aa61f282a911f10dce361856c840b08141b946dd8dba06ec0d789688dbb263c0d289708b67276c0df897080db071c03643e587ca26840d2898287cb06cc0df896886e7276c0d9898e855323840d388dc840b071c0d789a083c306f40e388dc80db23e40dd8982808b15f410281848037006c02681470286139426e8145026e01cc0b984c30a89006e0f0801b004a261c0a184e509ba0514039817307da151200dc9931a46242c0f081470292006c02283eb07ca01b4027801280db139427584a703c20c2c18882d3115e23f40d482a9034601b41b984890fed0dce27784e509ba13ac4da897b0db901b64de897b130101160f0890b003615c41b9806d0096014402285b30ae2262c0da893d12d1011645784e509d6129c0f0830b062a06a448a8233103a0114498848910b924562b885b2915f257c0d481a312c225ec4ae481d937a06a44ce4045932e06a44da401b808a0dcc00d898e808b27644aa896309ca137427583eb07ca11d44e884a7103a274a00dc963008a27644aa84e509d601b40258051126a129c4e984890b2622bc1c289d5122a0eec00d48af93b2255426e84eb08ea274422f83b5115d242e4d2814309ca13740a2890a934b001c01181350c6a0fb42db499383c2264c01389a5138e276c4c181a31341271e4e381bd036225a24e3c971034e263a4d2c00700461bf409a499383c2261e4c989db130e25ec4c181a314a226824c3c1e113b6261c4e181a91341264e0f08993130e26944c581b1135926960e181ad131d261e0278986932707844bd8993037a069c528898e932725c40d88a5112d1261e6db813492f7009c492494d8c6a15c42fc41e183c2008c003891106f204d20f0c773129a01a402786971aa607844e1494d8afa249449ec93d030925162ce8610927b081443e492583f631ba47ec4eb09ba11d42728119094e26744cb8993129a2076244845f1039018e0318a008f4700940884773828a050c69c4079862a0c0c0a18149015202b4016820880c7018c039877280c71dcc0318079130e0fac50687a3009e069c4d241db8aea076a3b9c773128a036447e4791828e052402e801280c701e40318925062a0c0c06284dd09de107c0318925028605243c8802301511e460a1814511fa1e4469c89de8f2301e44f3477380f2261c3c8804b11fa0154643418b8452032a062c209015f13bc0a184dd029202b4053802f083d01e6031892509de051c26e8149005a01e405789f5018a10ac4a240c580c624940168143029203144e381f9014d031602588fd018a06ac4d240af80a223f406289a500c6249405781f90356271a062c0c500aa01744a2842b13e902be01684ef028613740a480af0ee6107a062c063124a052401684dd09de051c03cccbd083e3432031c08b01aa251403180791349018e49e88fd0316018c4bd81ab0aee1c9c4e34063927a23f44c38063037e283203cc149028a015403c82230189018e06a8945011632944d2806300aa04d2652c987127a069447e4c87834a269249ec0d5127a25124f3c1bb130d273666e8187052211da4d8c52d02bd25ee4d281b3141925462d58c870d7924f602587909243017466a491d8e0e1c9248cc1470286355a488c143028a05c2486c90d131607144d0490d835606cc4e148d5828605140b9487d90fa244448680d301ae2352486c91110fa04d448c88d5120e01540d5890c9233244443e80e101ba23c2488c87d026a012c488890701c224f2488c0d301b6247243ec1351222246449880d5137121764c5896106160c440a289ad05a60aa442e80b510f9246602589188ec716ec6bb41358ec604d43c8892101b6241a490c76301c204d23d1c14702921e8a485c54502e51e8e01480128ec7247409a80d30f2224f239ac1c113b51a6e2cd85b08c8f06e446e41dd8b76340209ac1350606050c185814506f605c209ac1dd1386051c0a28647026a0b044c5869b1a9d191e6a787a303ba270c488864713161a6e0d381b312da) (q (ReplayFast.packedGroup 6 0x33ae0d38a9e86a30d446754e759956396a739cdbb004a003c08a46e784ca1b9a738c031040d0b460e5832305a1352e2f589d28cf30c9c33c46c98ab6352a0f3c6c903cd1da600487689b87370c5ce4e6f867a0c6a635cc6b1bf139b61ff894485670b7c15945f58afa17d2373c3250dce05326bacd7513a939ae04284029bf737ec6474e698022003c0644e679a8a25126fdc5dd1bf5399613782d49cc711540f749198486246237bc2430ded398636a814c922b0cf448a4e5f841a074430b4e5d86b20bb41bd4e5b87fa10dc21746e781fe1b9a72cc5e7022d395e2e18c809cab0ccc0a946f7869e1bda729c5990abd383600380c898af0d7c706498198ae369c4c0410f8056043a041c22f010539460e58c629c9f081c721c57d1c8539360e68c851c970824724c02d1c8f15dc0c34e45837e2fda721c027030d39062b9847a9c7f170c31b4e3d8aee01ba38bc1bb16090ace159871706d5053619284ff01fe05324e3c34d138d1e0601a87809c7708a408046e78dce09fa71cc00b001e01a271bc20d041238d601687949c6700b4015829881a32b6453c80d11635277e30589de9c6329c43138a729c5f001c0884adf965e2b7c0688a9c93630d4c4d84e2d9c46009c14c402187620082372c6e512b938ae1cf83f69c53074c04d86de9c4f0d0c1b5486f848a21ba711c2991c4206126b9c6911ae5367e287838708e504b605b843f0e1232ea093c12d024e004a686cad300b208ca64ec32f193932ee1a68b9c95fb1a3c6864ad39b3e08ca465c50f1975020e0418afc900b20144654ab79b6e008c00680a69443288455b80d101b22b4a28bc5191c462ef2084c517066e0422466cdbb1b6e0562402c8cd1009389622984f09c4716ec6fd4e218532160414e4e1f86a202e4294843707fa1c424e8c26713a11bde05a86f719d5387669d831a9c37072c6abc0b51aad38661bd835902e5385e6d381e69b2b365437441e38396078a70ac5370201384e26d84ed083d38460d282169c1f143c20f4e0d8a6e04c40804c63869e318a705cda703c50a9e37886f505a21c341534e09837a2f32703c35b06f528be5178b1103762be2702ca5d148e06f45324e0389d2136c23a4e0181be28c26fcc4370172039a247c4490a4e123a6e8cdb7004637425dacdf9171a2ed45394df99bf206cc0df8b729bff046c6db804f05b937f6025804f046537ee59b859d19c52206126823f110107d634583350a32262c5de8295050a07d40ac4de3866a0a046f14df99492069c52d4df7872e25e401782069beb0d5c129837a9adf0cd40bd8d6e9be714dc09781009be30cd432c85ef024937be19686e09bdb07040e281ab17b137ae06580889bd316ec50046c38d8623e447281c311d1379e1db8a929bcb026404f80129bc707cc18d4ab7945e2adc06f8b129bc3377c47581c311f5376619a8dd89bbf239c4d781c7138928865178a2101aa29c26eec6d50add270e28989c29bb728ac51881bd147137660be85730535169618d84ed0111066e2d280550335375e694811a9bab115c2784dd38d02155c2d84d6f8046081a4a0c17d1281333e66782328c0726b4301860713421a3c6b74dd1801a02a26e5c3651b95373e1b18c78935b17944d648cd8d5623324f8c51313e1174e18782a08ba30ce46dc45478ba6151c2e84dcd8b3a1a126e5c60d0c1635ba6e4c5eb00dd371e21f8b9d016e1c22220c483082103a622080e8923b24745bf4dc58bd22ef26e1cd750dc136f621f80e69b73179c1154db38bd60822190c3210dc136c626a8bc29aa71a440e8831a99d714b46754721814a354a384c7210de91b2636487089b130f146114ce781863622084c10919cd36b62f185849b530abc08049d5816a0d3c4ea4da78e0e1ba26d1c63906e536865fb81a71789367602c819a9b33197c14e4d97820a04240094d95897210423c4c3370f11276628085cb13b136362dd82089b0b154c6c24d898182004a6c3c26b03dd0dce1b9801e9b030a6c14e8031030935de13480129adf31e4135855e9adb06345854d5984b618da6abc211069e1bda6a9c51702b1352636a864a93b719dc4ed4d3b87fe10040eb40af89ba13bc05784249a6700bc1fc4d31805a1cea68dc02d1a313436135831a99d702d40af4cdd8aae154c3404a01866a280266ac02f072d3296008813a994719042af4c8787f20fbc02883ae98ff013c0cb4c2f814a05da5cec0b70a56057a5a3c945166d28360bd806e940308244fac281063527c6086815893cf0cd428b80a502b20a4403749df8c1a157a4edc6730abd27660498411886e10424dac5cb13692756293815e93a70cec052820c93a30d7c18d44d9805a13624e3c11d02bb149c0ae44e789ce107a4e1c335021a02940ac464b8a0a33922c2c3890b0915463258550937b01bc10781cd04c126d604981e689a7134c384421984321c2c38f49ad866a09540be89a5839a08224d0c6030c0e157a4cec34f168d258e28989628e470ca439149558afe25524cbc4331a751e3e023878e927b0ca44c0456f865a24f2010c0210add060e2c0818280e30f3c6b7401f803e01c2101c02d0405264e0238d32931f0ccc651498b8a3230ba1d6c05d0759261e01a8d1a93070d6c63f81669303140c6a449718a0636546a4496999720e141034963808a15f40c38961821605624afc53106c2) (ReplayFast.packedGroup 6 0xc34346808b003a103477c820d0e5a3c64366899b036606c447989d7004e1dc449f8077012e052c08d81011a711a0e348868d0d0626ec78c8625933606cc0d88624830716040c28183004e275c0e388f28d0707140e1862591e633844eb43998d221a3c1cc85771e190e6649c8399080e10243128a0f008a248a312c62512720e6420486910d1e1a0c022857d1a02244a341c625125e10ac3a2462592720e6420384091af617f44938efb0856251a1cccd7b073233ec34586830bea23645078929115a271436986251346230445581a907e627746708f0892531a344b38229019923663418d7b073233ec31388ab07e6009c34c86830c4e236434686d709b210ac4a8890891b31a0c49788ad8d220c5c186868d0c1e03342d082328d0735ec4568683008a17f4491842b125e24223a2c58b19f6251c78889330b4207140e188d9126e0a0c105894912521d144c9492f8da624bc4c681c50ee2238a497c1b3035a1dc44734913922606b44874683915a35ec348868d0c6e3c64341842b125e3bec48781b30ee2235a497c92f121206cc09e88d88d07248c01681f90d06259e2158942915b186449c8d7b073233ec348868b0d1a10ac78a86371e3225445078943134615ac77c82290e5233c4683847f0c2e1674509899312ce3c6c330877114220fcc34988ac9e37268c186831313ba0b540d78d8311f5254649c8cfb12a13c661128f178b42185a78ac9390c3235ec67d85fd12a23c4e07089c492a3162c2b389509e23250c49981ad125d17d6348868b0be9368e13a8da2927324e44f58f0f8aee1a443478f0d8b2a157a4cac1b3132917f6348868b0afa07ec2fe493993d210ac49c86d3132a06cc3b888ec827b07e409e4ef9803a3be2785c487135526ce0e289b29e131a4c5084ae380622b8a780c9e1038e23fa6bdc4ed09b61084022841e99f733ec2bb83b1125533ee67d8d671af623ec4f983bf13fd33ee6bd8d6719f623cc1e289ee9dff3c0c65c4d7b876235ec0358efe83030c5c1828181030e15f41064d7b9af6394c1d88f0113d632e47818f079ca6160c782c5cd0eeb1dd44d14f0389da136c0f08ee908493c066bd83b107ae06cc7808d4113293c062c185cd13353bfe6bd88ed0b3e3bca77ec1b111d53b1e47181ad11cd35ee6bd83c907a20ec403588f29af7394c6bd88fb076201aa729c5771ca535ee1e589fe8eeb06ac4e24041803201022e6c6910d1e3b1a2a8c7750aa2173245bc68f0d1a22da1dbc3b7003d22de2d1849b0cf522d62b383d11af51986347868b05261982459c68b0d1a22d445b86a71165394e348868f1ca53bee01681f90d053be620683829def12745a54ef5933601244f74ef38d221a3c2c1855e8ad315a422e840706fd3bc62c5858d13313bbe2a48dee850f0a1c0784dcb8d1a372a776c35b02cd38d61498e349dd70ffc2124ee983f22c02683c5931a0d3b9e22e8a809dcb068c5304ee38a1e11ca717c00f1c5d3b8628481570a893b7e19981249dbb14340ac4c758a0e12fc63a4edb866636e276cc599074d39fe05f8baa8e2f1c5c73f4e6384e2398a76bc3150b66170c181820c92e30ca44b84d97866e365c6bb82a09dab06e40d08be4928315cc4a04ed395120f245524ed185361be414c4ecf838607040da8a549d9b29c40d28bc89c1f11b47074a259442035c06980db14493b2e07180e114353b260068007014d3b1e2d3855e9d8b00bc1c94cd5883a3352761c1bf034a2f92760c30705fa0a6a75fc0f302213af60d081b714c13aee28c80ba9d732ed414589c511ce37860d9898c9bbf37846ef4e339c6634624f8c33713e1041e22781069d6f0f4461d49d1828a274275ac4f90d393ace5728eb183f2108a6f0cde1038207144ee4e8f9bda3a3a757c57d0bf93ab62e185b29d5729c40d78bc89d5336042ad865e9d4f15cc2bb829a9d4b15d41ca48a18cd62282751ca2314d6038453c4ea1867234d405d4ded9bda3a840d681c314b93a866f68a65035229f2134c1111c45041e13481069d3f15f441540fb827203ea74ec29f053a0cd40c24e9b989231641e28a9c973f0cd45cf4e998af60e3a66ac57b19a93a5e01282a09d2b0d843398e6493eb0bf414c406b80a201aa145c28b13e91d0634682670e81381666e8c9494c7298c74b8e95034e06fc7024e9794c6071c0d88e049d2b292c0d98b7494c7298c74a81a30376381274acbd9034a29f2531cb9b16fa06bc52a4a539d2a294c0d381bf14c5294e52981b316f53a565dd8aa5034a2f9a2bfc57f0cbd3a4e41384b310413a46187830105413a3e7478bc5179a071c52d4e8f9d1e29cc0d88a6a9d1f06cc0d78bf68ba715dc2b98d1100de082401585d29d1b15dc380486d9d1208fc122886c9d17156c2a9865e9c43209c25a88109b330a7431d8e211b313a2612082470f8d32960068ca4930302542e489809cf7051473d81009827262c6098bbc9d0f2c04387866308453a1626e8e570b653a0e28886f302a50ad618d82b504653a0628c8ce28cc316043304e7b85960c6a59ec01104da2cf228bc33f0a2d0b2e1658e7a85670d0c15940cf8096033a706c0091c19376e0048007018d328e65184f08e2f376c0e387169cff2bec58f81bf1bb539f61998cf50ae615c40924e7b81ea39e632182728a5314a473bc0b91cb51c8619d872092c3144c19d809f12c1))) (q (ReplayFast.packedGroup 6 0x1a3c2c18d01003e3bcc0308399003e3bcc03080d30b2a04f2069c59511f501862d4801f0f020604763404180c2010478781df11f6239c069829083bf170c0308f0f0ee2077a18cc3eb00e5018600f8ef30b2a007c78189791dfe138c26d806102ff13142a24061803e3c0c030862102fd018600f87811dd23c0c4bc89f11dfe2c0412c8061098a05da030c01f00c23bfc01a83f714a2007c781897905063ba427184db0a8a0c6420583b6863310f445e4061803e3c0c4bc8eff0082160c2e683db07be238c1418efd11f501062e1801f1de6160c030804106320dfc77f8ee91e0616b44bc83f70506173406f83b79246243c0d8891686ff007c77983738b2a18da18cc04100c2170c00f8ef306320dfc783859507ee0dca1ccc59513890dfe0208061003e3bcc77f85950b3e0fda18cc04100c2170c27184db0b520dcc2a2831886e7007c2c184ed09b613a465c8ae51dfe10946ef8e3515c6357a18cc5a90082018400f87810b060fdc2e683191dd2060218cc4db09da18742e1842502fd0a0e00f8583006a136c27489cc820f2b8c23b4041803e3bcc345810707ce168402082831dd23c0c4bc846b0c420c640d986d913510c66310868b12462844205869311810a0e00f81071de616841f387810eea0606030831706320c346ef81c51d71010600f810707ce170c02084c512f23c0c31b4041803e041c0208c8b003e041c1f385c316021e044bc81811dd218da0c0c317060a08344f8825902ed05fe345868d119e10ec4184107803e170c77f8ef319f6165431b88b28083170c00f8ef3160200d427684e309b60104212809d014a06045728e0f08d631d4083859d02fe132a083c01f1de61e041d2849d020e32f20c0c01f0082130c1ed8b0109da136c2e18425014a0274779803509c613a42ce84af02ff34f40b940d3803e01fe2c180778d221a3c6804041997213044bc401f80ee05fc02e86c100ee394c00f807f0082038c4e2404180ee05fc2e685610ea2034c729801f00c201fc67d861d03020104646876f038a377c16189cf0b1216aa0c0c9b3003d05fe00f80771ca605fc0c0877482ff05fc03b8e53003e01fc6bd80d901be250c77d892282ff007c4ca807f01a601dc00f8d7b19f6101c0208c8d0ede06cc0e389910cc21d0c2c489ab116e0a0a0a5c1b3134d034e03b8e53003e35ec0698a0f0afa17f4782413d8356268a069c077003e35ec06981b30bfa269c02e86c081a7034c03b8e53003e27144e481b30afa17344c640d380ee394c00f8d7b0d1e07140d58a0f134617d40a585a717dd01de03b8f0f13e6007c348868d038a06cc4db8f191331007e7878077003e23bc4f98027027a246c034807701a627dc0278ef106e504f609e817e86e701fc03b89e519f61af4646876f0e8505fe03b89f3136e1dec0bf41df8c6e22b2069c0771af601142fe891b136e034c49d86d302fd007e6bd801f06e6077c47f857d0bfa17347634291835a238a0efc0510522077c1cc413d9af604f20efc3b703be0a44505868f0d22167c2af8581142a11741bf807f1af6102445c42918d221a3c14843b78d221a3c14889ec873336dc493437f89b613a4701829708e50dce00f86910d1e283c148c57d0305007e03a801e850726a426d868b09d211cc141899e83bf0f8c035401f80fe33ec348868f11f623b42b1861d0b3e101c2af85811206077c46b83730e861dbc3b68c8d0f0615a400f837f11ee236c2a8854f0732238c0d688e703f2198c1488efc8733167c3a8805d054a0ebc23f849b0cde24121b9c8fb0b1a1624471890500ba1b046a18dde83bf101c30e85630d7a1cb464687770ede16ac2a5858d0b9e238c0ef805d0d82239a03ac02700e90a0e22e8693117506060e28de082ff06b44cc407f80ee35ec4f78e5313fe01fc501857d0bfa173404bc9bb035a266a03fc07f13ae01dc4f78e53030227fa03fc07713de394c4ff8097140a27a42b38cfb00fe266c3a8805d1ad60a941618965140e18e42c486c11376187c2d5876d0f0619bc23f848b075227ec1f181c511e501fe03b89ef00fe0a0c0bf8e5313fe06cc03a88f285071a4434781838b3e157a04bc07713de394c4ff85810b9a189203fc07713de394c4ff8d7b19f601fc48f814b1406025c0c18a048303070c0e381b1137623cc37e899a82971a443458eae812f27a42b3840d1df232343b78693012e22dc50385891ac5025e32489e909b61a2c27489fb08e6117445d407f80ee27bc72989ff13d233ec022802d0cc6280c0c282750b02281404b829112b2186c03f409780ee27bc72989ff1af6060203fc567003e0dcc646854d00fd01de6bd893907323c3c4ff85670d06281404b80770296247c0168663030a06041488959076e32343b7858b19f61a3436b86190b5506064eb81c7038623cc09e89ba829735ec49c83991e1e27fc3418a05012e01dc501858b19f61a44346814b16e20a444eb81b10386266c78c89ba8297159c77c8c8d0ede103450284db0d1613a44ac847b08c621cc45d85c70b55025e67d80450afa17f44dd81c5038606b447989d71336009c1418ae30302281c6d1895880ef0e6450189391e1e27fc2b3858b19f601dc48f81f9137607140e181ad0c3e23cc4eb899b05061684503820b12ca16ac6a3899280ef0e6450181d912723c3c4ff856719f61a4418b830509c6) (q (ReplayFast.packedGroup 6 0x214e05c80b710a5234e0a88e710229201640289c10d6e1ac446949c1900a270445346eb98ae1baa145c1f105152726673810093831aa445446dd84ce2bfc150426d839a0bfc13682090dba264a10bc34b031a08fc10b49bd8fde0b7c40449bb816e219a4dbc5eb057526d60e5823b1c3d134e11d81cb13b2134c4a849b386b60ccc28a885c935f122c2438b5e8ca300c4723463996be2d9c2438b62817b18e405e45658aca19423b5c76b02a500d601a8cde9357145c0ba48dd91ba06ac0db8af6935306a40da8a46934f14bc1d749a594ae26945f481a5155126960df81a714cd267e31a8bbc933b119c264417f8a0e05fa4cdc3350e8126662dd8636859b05ec6bb42c7859a0b1c18d49978b062b8a226c50107fa11324cac53302e1264e12a8c84932314444c4498d867e3aea4c4c5730ae2045a4c3c00b000e04ea4c2c0ed0556048a4c0c06f0f02108a49cc43d127125e60a28dce83030f240c04973847a386a482c507120912a629b84a892df0cc46fa466186aa19823a7c4170e9d0c5e182831692d7007c4b548df803e237a4b3c01f1309259600f896e854f0d2c153495b804637fa15ac35d056925660a38b3c92af07ec75942b3863a0aca0fac14303e9254e00f8de292a30cac4da40e9812603a23c6cef30f1925062b889408517007c145494f867a37ea4a5c5351176059a4a4c535128f0ccc1ad885c852f0cfc01f85f3014a1c8414b89bc88eb113c23a4943839a352a49fc68b1cdd24ee1b2831a8b9f173c0d081b714b911ce19e8472927308ec05c8eb4926f14844ce4933864a1b82497c35d05b924a645b80b50e11249e52f81a7152d248e63d8544923f35d4325491b88921192372c3430dca192a471c1a711c5245e11c836a92271b8c49e490f8a2a3962482c52f097e15122c6c43d0b19103628c840c9207119c20d48f78b9e29ac0d28bc491e702dc6de48ef8a16047c2f38bc288e7095423946e785be1b9a46dc435175d23665108a251d9628dc06e8abc91af077411948c595a62306006800701510dfe1bf86e08863148c21c839b086122f62b98c948b23164417644a988a604a425448bb8cea19c42af48b78a422322459c5311dd922ae19c815290e714c4285885d8d8a059a27fce7f0421119627f80ff08c920c62cb86430abd1e4629880cc8efb046c17d477b83fe0ccc131477580fa00ac5a2477196023a7c21146c58b3a1b1464741838b76060a3b6c423130e00023acc6810e8219ea3a7c5bd0102100a29ec6351aa10b5e2368d8e84fb1a443468f1684f700a41c842798a7a0b5c0cb4277803e09dc4b9898904f6252a13bc27704f209f44ab4469807a0f0c2344745803e06e40e288de8e87007c0d981bf12d51cde0d081b711c51bf600f898d12de069447346ef8aa619ea14cc30f06020a6236cc17903c91b3653b8a7d077a29e2350c85d02691a0e0058d268cdf18ec73246639d2a277a312c3550c4919861738cc28c4b0b9c565461f8d42161e2c381b5037206845ec45879b42068c7044317862e161a30dc3bd07ae2a122fec0011d7a3b322fcc1b7034206e453245f5803e081a2e7cb75170606ac525440b865e102a2e3ccb302cd163628e853e8b0f007c1044569865226022b3c01f062e0c14129820882bf1c240af428384a60a0a2b1c2671c4515461e28a868a9f120c4cb454b86d225d2274c6ef0a7d077e17381de89b708441fe80bf08662eaa256c5e71779129619e85e9024911960a6874f08c9126e11c8e1a88f7144423bc5e9190111ce2f489a4881b0cfc0ac440b85ce1cda1dbc32f04ce0b9c14e439984ce0b9c1aa82d286ff396c64b86e28577094c6444097812e3012148c52f094d0a0e1ab895a842b14bc2a241e18a6a13c20efc32f1c0d06061e88de6829702dc4d8413d8a62047a083c0231a65034e2ce86311af1025e608848d16b501fe15d821480ef154c2ac85f88083142c72a403b806a007c3c88d4c803f007c01d807713ae010422c89791e0626ec78781c313fd010601d804113f6007c7798cfb0b3e16842ce89ef1dea1d645034077808200ec4fd801f0f0209d4779858319f60a4c5718a0512b2118478789ff0aca167c2d0859d13de3bd40a58a0680c3186c36c4041803e01fc01d801f1de601042ca89fe808300ec04b80770082018203bc01f07ce3bfa030c03b13fd010600f803b13363bfc1f481b311e500ee00f80611ac200ec0698041003e3bcc2d081df00ee07841414077934e06c44f0403b8076018400f858309b613a467081068077007c2c18077003e25e4781858300c233e4069803b138206b44cf403b803e160c4bc8f0301a600ec09e818115c6077c141403b89c6007c2c18061095a33e42748ef30b3a12944bc8f0301a601042c3878104ea2c0467d868f0d16197c01d413d803e160c4bc8f0301a61a3c34584610cbe04f2141c9af036226320efc1ad038626420c0c953035a253a09ec9cb035a26a201dc03b142a272c2f5813c807715940c0862b027a16ac2f5876d13ee269c01d8cf1009235720c0c9b7131a273c024814b8c7235743be8650827b18ac46281ad1e162662069c0610082007c06983eb141e01140f08f131245034e03980618082007c779806103c223fc06989e11e0206bc507859b134d034e020801f03c23c0c4bc8eff1de60a0c1f38a0f0b42052a030c691003e) (ReplayFast.packedGroup 6 0x1acc41941938322064c350831a918f094c0e68331118d09be2d9887d00f3170c03c419384de064c4ff41e18d1a078245cc4f509e622e24c6c5711c7925861cf85970955055e26a815691a335e4468493587ee0fc42ba8cf4925302e4532445188a20bda0cdc9210336132a0e1c0d70352070c494859b0b6a15dc00081bb036a29c20e1c1c3038e29c206bcb1b17ea035c53c492998162a7c06b8b308aa315440b9467d88a219f2468cbd90c21233e08086070415231e15d8c630411216605b80b910b122fe008800b1cd22552453ce4b041906a65e28eab038206a244dc68f0bbe0c5a44cc001113229e40d28bd4913306ec77248978002223e44781bd03462f92447cc23034e2f52445c253039a0cc45d882ba910b10a4103439788960e5a433cc5702e521860b081729093051c6544805847e24a23a7c4f709ea20623a2c9990c2d1bfe29084e9116d1b9e3a288fa8bdf1fac35487e8835306a453045dd847e2ed2289ca7114c206b454f4419840e0d0c571436b9bfa36da1a1c20d0afa081a0accd530abd02664048099122a05d204cc809013205643588175094a37c432a883b0c0218142af41758d6e20e204cc1590832056429d88050c12010c1a1888b110a026405c8175064e0c9442441758a3a226c1bf8846813314ec0ba81430a76201429a868d06d6112c289896109e2219404c436b8a76201402182eb026605643048343087a17fc44f8c2486871adc44c88c3112222241a182df063a09041b5871f192e147473b45bd87b20f3454344199b8a25d2190c3fd017e10620acc159122a0c2e45386b90d6e233a0acc53b02b20c2c65588a70a22253c0ba430b82b2112c35c86b10d6e10ec46888cf0d1a14d42888657129e17742f78867129622ec185836509e2214c49a41598a760c840ac8177114e37c46558535087a050c28b8bbd0bba31ec45d8851113632e44304159864232ac453853b02ee2dd419e80430a6a1a340a185170a322ef44c684f10bde1bfc45d84030e9e12bc0068ca102b10c8621e853b0d721ac435b88c7117e234446783fd09e60c840bb88cf1be2234429a8c8b177a26ec43385dd11761062190c043112e0cf429a83fd118e223c5ba85bd109a0c8404886e70dd2192425c8a0b024916f634681430a2e14644c589bb10ce13c469685bd083132e61fe8418914f229435988a6995722a435688a49917233c28b88d090a302dc05c885099130fbc01483f698f717bc6e544e789ae139a636c5a30b2e0fda219c5151d4110b628e83fd086610b22dec5bd19c52dd619e84d708a2054c5ba8c8e98c700b4687498181462602608ce79127530160a38e248b4b169404e801297b30744106493b8d1a073449d4bc594f22f540d58bf495d319c43468ae904e6354c45d4ae98aa6155c2aa827319d126f64bb82fa931b1774574898c90cb16fc735409985f6026459b485b90b62192099c9bd0ff504ae099812b00252f0e36986de913f222c453864d113d17661b385d90bca252a4e4c33b02860c6c6a981cd0c2d1b7e13382dc8bbf17c42ef855e8b4b1b7c00945519286032a1face470f020fd2165ccd703021544618416386c6272204cc33b028604a4097816302c234f41658d090132169236fcd090dbd2e26008845317112ebe004811508190a5e4a1829696eb17bc3324b71839a09541034b6797de159a42dc64d10b521ae43486b310cd133643586a910d1039e0af84cd01cd2d8e14389a08ca7194c4ef4b5f8a063652497c193125d2d6e0478dc6968b0e1c26283f0967b02dc2958e750295016602c823295ff14741fe87108f2b0244239cc6b064100fe01f8473067a179c4c9802d0c061e52565c5ef0bba157a532c51d14bf0cb41bf44cf816e133a52ec8c11a15295e22280e6948f377437841f783d607dc18d44cf929a133c4794a25886e02dc2684a218d9e1b4463186d505e61b8250ac07314c50a1e3478cc6830f0d9434681cd0e42029419d8143050e083c2ab8afd0062061a143c14306760294390831b050e083a509c9db166d03d607a8394942314042088eef0e8d283e04880e68cdb19b409b497d84ae0cc42f581cd0c6e0824303897c9417170c2084679816e0dfa27ec4fd0c9a19e24d8c2591c0d254611d81cb12a1180e1b181450c051c26636856e89a31c244d844838bd602946d840e7816a039c36786d118e2120c26888c8928709544a14a07814a372210cc241068a072c10c895c86572bf43ac42a786560a9a502c23f1ad90a9e0e582a693ff2fbc13649fb8a3211da46dc52b017e084465588da82770ff427f40f58016115a02cc0f500b204ea251c5a30945195e29a844b0a221a2c08b8c8f0cae0bf41818d3f129527de2d786368de71444379811689470ebc251805705f50ab62888153022e0bfc2f685db13b60ab44ef49f388a2361a2dec5bd191d255629b8d3d02011bfe4a583650b3e184237cc33f0df2255437f840c8137026c4f7c0a100251be601986f91772263237fccd5131904162298129020a1bfa4a3c511128d26ce29c89b293db094c20549e98a5e047a4f2c3ff0abd27860a18170875300bc30a43a7874e0ea42a980070725277630283a68e2302e438847698a1a050c297898b177a17543028d371a6a18f43a784030ed210324e7c36510e527362858544932b26542a249cb86c221ca4e0c32f1a09))))) (q (q (q (ReplayFast.packedGroup 6 0x72c221804312721e140b4834b10bd1e16221884506970d2c57f40898112206c04480990fee24dc3c289390fef02a43ed463f927a025470b40898152022404c844b90ea0d6443181691272212a1acc23b1c3504ee09d87b0811302244da87d6810f0ccc345853706b20514225865b0a22323c0a984f10baa100c042808718ae18fa388c09301222102373c51912911b462e285c90fb11ade3f582110f890a2619d8288889b1a1c22646b391ba22ba354c49d137919f61aa89c086170c2c41746758152209a32cc3df0c9d195e1298c9c8bc30c5c50045dd89f214fa2e9c33f1d01153e3008339064234d426b81250bc234dc45d8d86813310f404c4321867234d40a940998fce153c40481750d721ac419087c50d621ae441b881b04221bc437a86d5090a02646e285d281331ac404c87af127a1f6a2a8c6b110750c863e08535102e20cc300821106421bc433a867111761b5469b8657177a12bc41087ab029a1fba2a7c8090a9e1adc4448809068a1adc2a788c30a3a0ff404c8879039608e4388454f9012154435887eb10121ac42a8881b10121ac42a8897501322ef42e187db0ba6024c2a786d08ba713043ed45918f8e24f43cd45678a2e05da2a8c51712e9136e24f82fa8983024c11d8df8895f0ce432c8124883326d43e64189935605da016c189006200b42064193839a064a03cc5b300f23b5a137c043176d09b610680008153026429d80890152106413785510bd6159c4db809d06ae094c0e68331028a180c061831b04da397220cc099011202a430484af0a761062257c099011202a4304896f0a6e05a425788c70bd2034a257c357119e0a0a20cc4db02e50a2639080a5083109be4b7835704a60cc414185a10416226c70a81cd11aa05cc15a85910e4102a62e98099011225bc1ab8253039a0cc414485dd0152376c257826f05da222c0218d0b0dae015c67a84c084df02240e6809904a60d5c1988289095e09bc36486a90d6512be04c808904a610f419883570512177436984ae81530264198808904a60d5c14485dd039a05a4463867d0152010c359c6970dae1fdc26040a98cfa0264044833104a60d5c4b782890bba05a446380c104de07341768953040e02a401786a90d2e1fdc1f946a998f6266233ec09901120cc41298357051217740b488c7087a07344bb85b712d20b2c4084289839a37f414445dd813202241ab896f050616841058e1504a609bc19881cd0a7605cc0e1899886d71b9c4734289839a0dac44241c38d162ef428c8288833720ec35688328113026404488970386066c2ee85eb0c6e16b42d784cb0662032c706814506b2185c0e886a90d92391a265c6010bdd066e0e188970112245404c853b00e6032c29b816910c2066c4cc85eb087a132a2d2c6010abd132e31b85fd12ee3a3426541c3912e022404c853b03861acc2ee85eb0b4a18dc1f5867d08451ace0448897122a026429d89990bd6169443341c380e602640448897038617ac2d2853b02e617ac18b83311a961c84503830f06120dec4f38ae305da154c02189c88b4b0cc429b835918ae040445f8e5d025e16940518a0c8387225c044891501321acc11f843d1626070c46c80b506de028c04e895510d5225e04c8089122a09644cc486791b219f605281728bbb02242e9c9151331144e1c583f2899b19f425544af8b6e144c1cbc06710210af605c80b710a90a263b58aca8113026419880890196383414481691a1e133415e85950d2e397a15ec0990112032c7068289099a14ec198816910c2343c0818537057a03343a2859d019a18dc3a285e50b3e12bc1cb83f2899b05a41ac8537028a0cc402181670ce219d45858e5d17de1804688817d0bdd0af6065853712ee132c2ce88d10e8a176431b42898112026406583590a6e05147068e690662096406689ff0086059c0e885bb1aa62ba40b48d0f041e0a240928998841b3b5444b40898112026419882bd0ec61654106840b0086185c0e888a6841b0af42ca8763011209bc04c83310bba174c30b81d10412083472486c901320d6429d84cd02e51b2618b833114020dea2e9c33106b6381c300894b131a15dc2b982ed173e05442e945dd84de2c2a15ec2bd0086033404c853b10ce136e4fd80d2857b02241378099066214ec5858b150d92177426d8b311c32374417683311c3201cc31b85e50bd205cc1b785370202254c08d82bd040e00a418783ef16ea0a82598cb310131177629d8bc502e614ec044809906622f1470c82ed04de2edc1ac8bc912a617725e4c09906b214dc080812f117e14ec0448331178a3864176826f176e0c5c5008d0902f617762ee87e6978b2c5404c808904de2c2c598c169099b27ec2664b15813202241378b0b0a6a0d6c0b386050ce22fbc31b4b0b86620334346835b06f627fc17681d11bd117be1ad894a89b7167c3a244cd899a14842f784db102d299657c8b15034e2c2a44bcbc9034e302a354c1d11b1916fe1aa828689830fcc1fb84c11bed034e41d86a910710226532809904b20cc429d80cd087a1a3429a835b0086059c5db89ff01a615542df8727178a2cc40b98331028a040418d8379025e02240fc889681130224166820e978b2ef44cc4b758982197a598ce7b02e5299604c8259061207444ffc0cd128a3332359c8890d66221a4ddcc8f024a144469649999072) (q (ReplayFast.packedGroup 6 0x15bc232c6e318e20844222ccbb0fbd10d63cc879b09a61eb2074c0e906a30da40b6816f0d2a1ec43d98419065208ec0e587c30b9618fa074c16f0e22106407482410ade1ba438383510fb625443f543518086209c293816f0e2215bc3718c7106a109063ec82411225106634f898f0fb61fac3d785c30652072c208c23b0c7d0d4646487e684831fa43ec823b016a3942074c79906b21e6a048c82d01ce03a404888090c122eb41a04091902e20b407380e904822eb440583510f7210dc3f080b902d61e84048823f0e110d4611e87e085cb19342324241905a1f9c120823d0fcd0b8e17187fa84830b9412087950f550b960b587c08473276c4af40e9905a039c11c88170c120b943e6880d01d2202c4ec873f0e8e31c42a4814b1bde327a074c2e50f9a091428582e50c12203434487cd06a21e8409f893d0dd2152424280e90ffe265426184c5104e200c292844909f50d4617287cd01261824406816b144a1ee21a4c83d0f5e171449e42e585ca18241a0c83b0d5620e2172c7d70a160d441a483410e221eac42282470dd225c425c84110b86323c19c82e48823140c208434182d61f041a083518c1220ea1a2c6551a6d0d06049824714490cf674c8cd90c6d08e641680e7102e1f9c1a082390832203211cc3410472134c19e4239847210d41a089b5107508e60b5834104721f6c3d883510dea1b1c29442398682072c11c83451c3e1f121a2c0930472072c1a28bbd0b862dfc3818c7106a21ada1a2ce1f10790d0640b87e70682134c3eb434190121f9c1a0816b068a10d63888799048211ca1a2c239068a130405c870b0d9d0d063eb81710f820d04482876910710d0641389d50de21c1441c8bbd0b86024c5bf433d8d561f6a142cdef01221ba425c84110b860aec46388c4849307341ab8259066211dc2f484a509ba1b2471b42439bde024411f8c6a847b0ff4295843709fd025604a8e0b1279039e416824301ce08f4124816f050a20543d487e50d3e20dc281898f0b8605b43df8351012211043784285902e08f4124816d0a010926020898f0af20ccc285868b06ae094c0e6896f00f224fc3b5816d02de0a1446b8a5d1bb6222a11ec23d0faa20544c785c3012605bc3d48b5f108108f640b816f0869039e121833d106621d412488010fc21f3411e85690b921e8419f86f70a2e21cc3dc8341088a024c07346f790021f842b487a1039620340b586f70f71092640b87d710ea092440387e68493092443a85fb0a2e1f9c0e58d570f811c9608c872518fa0bea43ac5fb102e273c19f84358fae21143d585c90dd2140c04a83fd086a2de219ec833067a205a417cc3d18b20f3c54f481985e220bc177433d867a17ea368c3f90b320fc2357c2e5101117ee40486af10750cf6121850b129e0cf44e785018fce236c3e04243905a205c35a82430bf61b4428087d502de21042e2c6e909722762280c5c502de1c440b6850106d221d440c87e710f2295c34a48798ad21ec43e38445141d20660b78711015a171440c48758b8a05bc38880ad06d2206456a8229158221d405b869490eb171450848198c5a2b82403c5690f55090e12188168f7705b43dd424390661b44353816f04860d0e0b687c084870d0c3f382430f550d0e0ad883b02de25bc1298079039a0d5c198868d116624ec305860d1a2e190c2af83431182297456946d18da220f440c816d167a1f0a368c835103205bc3d68503100e1f64368824b19ca0ca431f86e305f205b46388b9d0f85201e40c816f0f5a111440387e9048621c60b687c2848702d4121809114422462403c33111661a3440c896f04a607340b680791a2e1f0c40387fc8d6b20e435a8808900f0ff465d852b016e2eaa35ac6b51065039e05a80e68eef1ddc40688370d6a20f23bbc7770d4e1abc4054777900e1aac41a4015977a371428c8601067e050c346836110ce182400a4723966e1c8c34045478eee151a435c43d0dfd219e3008605064112be33989db1a6e12ba0e9c1d300251c2e3858d1c863f0c7c1a28916831314ec0c447238c02182459b8367028a1a3431d8643094a1c8c18d4863866226c200ac60512b23a0c69b8287002a2ebc0eb41e3846e078a02cc36700b20bea430c33513a1212e12588708e47020c0eb8ca505f519864a286110b42198235dc64312751ae617386ba8beb2f540d98c228bab1a3419a89d1039e0d8413381451aa605f40bd89db024e2f0c17d45358b3a0caa28fc335039a17d44bc445b861e0c0414e411590920452058c8a11129021e40b8443010e02c416dc8090d7220ca058c0870a6a02a40b487d71066172439187aa8113144472b8722810f0224304883b010e1ac4404408781520224304853502d2174c043883b0d12147c27a88450e221eac41083fd0dc61ba436a813f05b612e43b380b108b617722e9c60901a5021e3458537028a14440438c810baa2e2229ac7c1011214ec425853506ca21840b385d31331218604486091097212c41d485f82f20002425c0a90fae024c1228a24908b1f5c49e87aa90831f5449e87a88ba7182c30685d302e51ab643d86ad10ed20be1ae8d048fef36ec71640778a322ef403b83208327007c0c94785839a3b5c1a18b6288973014009408981121f9a04cc4f509f2212a044c09901520224225434b92721eaa044c099011202a43eb823b126e) (ReplayFast.packedGroup 6 0x123461340e99d4e16d203bc46b0909016613a80e900ee0164485853b06ae195c0b981f501a618244cc407784ea03a403b860900ee08ac043805904ea03a406985510cb60c8416d88088643209c29d84c71d261f0433f813903920ff43fd42db84ae102a115c07704ea103c074417582ea202204cc35d03221b7a03bc9990456016413a80e90a76026416d826700ed026611580870cb63a4c02c8c1301321f04290843b0a7e1d943b38c710daa0c844e387fa868f0d1c1a687f280ef0d5c19c817311aa01da190c087102612bc3d3422b93320ce411585db0a2a0c8413a80e90c1a066a259cc690c1d09ce13985dc890b2c04236829e885f0efc6294105804e3a5a02cc27501d2016430481050cb6034a082c27501d2016430485511012095c205810504ea03a402c8609039211fc33f8e930a76131c21e8c5c881f18242e880d28393072441d432b8c0e2e5c4fb89a083a7074c569422f96d61234624405980b2041423f827501d20b6c197819b06c6051459b821f0655016602c816905b501664ba810508fe09d40748363028a0cbc02c819b166e08bc195c60d06550166197827501d2102c082847f03361a3459b82fb00b2183466e898712f232cc0c282a1081e196c4cc4059861e099c02c4105904e041421780871db609d42e980e8885f10bc0438826885f266408289b30335085e26684a6820b09d4074853b104e021c0bb8363020a04246738e2912a903a625987e701d210bc10b87c10336034c32d8edb087a11fc749851b116e22e427442178a7605cc10b89f10f82022c21e8804842f121423f8e930972085c3e084c109ee21aa260c823087a13cc37f44859332196c24284b9887a1f0423f8e930a76131c09c84b9023a1bfc27987f48973032c05f8af2890b0d6c346832f056a1212259c82709661f9c054834f0a42232405a86f50e1a1f5c11d8d1c896703a43e0447380fa004a1b9c3730c2d10be074890a87fb04745b7427984f20e621fdc5c11a010bd60f981f1084509ce3a58cec81d303a43f3418d8c8a09ca074c7ef01d22cdc17a834b0152167419783fd10c60b9c3408641028a05a44078cb304b208f429c868d031a08f441c87ab1252205a0c6c6750a3602a42f5818d0a1e13c41fd84b3097211cc21744b989ee10ba259c4b11b3e38820c6c53b098e3a4c11f8c0d1796303c349818d0ff910be21787490b1910be21e80b9085d0d2e0b4834b0fad121633085c10cf90ff61b38145166e25142ce81d1065503a607482f502d21eaa17ac485101104fe2768e1c81d3121425c80d30cb6021c28e84f9033603a405c8817104e20841fe852906fe112436382f481d324e404384f9027e14ec40d8829101a20943ed83fd096609642c684c70eca08fc4df80e8897324e40698339122a36e435644b389662092257c93d0fa512160ba854b0d62145c41d44318b1a1d24218447389f213cc3d689c31045119633b8673172e10d2156c2ad170616a43c58b4d1d1d1116000870f0ed910de0d98af6886b108c662838d13c9106620c8a59177e06cc5c0443394f229f41e48a7486a310441a842ff85fe1c6a20cc419034e06fc534441997d6069455543c1878210640d881c714cd10665f481af1551104620885bd105d10461e383d307aa2a2a1e0cc2d14fe06cc5ed4353953e3a6c1e08a9286a33b4c54e403380660e4a1a4c05b026d03be0778d0285e716742af42b589ba139442e423d842e0ce411e86050e450ab65fb8b4f170509a6007800704d10a1614282ad0bda194a0eac1d50b710a16305860d0de509ae13585db0bda277c45d865513e509ae305860d086501de6b98076848736fc16e402d867e1464630802c84830c1c187826b11ad08f6302854e842f180443386670cee12ba0f2c797023a1e7a0e4c66b0ff504ee2aa85b4822f0e14235811681d3148c65b40e782ce2c0c2ce89450d02124c6a240e5867221ca048c0e7105a0244072881702da03a40b7896f03ca096403c81cd06ae2eb409d87970f86140c142413b975a18240b7813b06a61eac0e48bad06620964304835702de04ec1a981cd1b860c943f8860715fa2fbc36441e584b201e40e6835706621e142df8a5d056a181c5b3413b907a1ebc29580b714bd03a640b825902da2eb40b7813b0f820d4c07487ab03930cb46e1413b82da04ec0e48c9904861eca0e4cbad10e104ee12c8bad01d204ec0e484651bdd0726196815b1bde1b8c63886b70086209c2938678827708f43cd40e98a561eb43f488c9016a1bc437a86d50e1a1b8449982f30fe2102c10b87fc81cb205c3eb8091105a03941a1816f06a61eac1948dc281cb024441680e701ca05bc38886090f5e0ca437086e909720d240b786090f5e140c505898e81cb03943e787e30476072c6ab87ba81cb03a40b780e5027605b43d8413b81ca0da40e4813b131e170c1b481cb0d2a0ca420841c98d2a1f9c19481cb047618fc2e58870827705b43d940e582b614b409d852d03ca07244c785c301ca16443718c71088903961a9852d0e2203920e4c52d02b604ec1a9852d039207963f388c90de21b54382893d12a21eb20e4c7110d16263c2e180e50b221e6c37483291d0a0914383863f0db2072433e87dc81cb072c05a823b11921bc437a8705090a1c340f28e1101c904ee3e38437027503a6074835102de106438884350482))) (q (ReplayFast.packedGroup 6 0xc2c1ca43f3828a13c4042810083030fcc0c08810894b0f5c1df8c1e890b119c27344818bd618da23dc405012111e626b84de88ef14bc4914469820205c2223cbbd1dbe1d6c0bb444595ca3b42221c5450a120242220c06900e601441f742a78d0e0a9a13cc26706aa09e2213c32f0d7105360a686cb09f90dfe02b807a86b31fbc410864d10710ace5c78693172102d605a8725056505a6126816886a30d441bf8359084e2a5221ec5570ddd07560ea8232835725ac4b281ab11bd000e116800284870d7412143538d160d4a21dcc1718360ee453c44378b621b442db441f8be2107a218c43114722c3c0d28b04886310c451681a7145510c60df8436836706cc5f181a5175106ce0df81b316ed10be48a8776884f0dfc1de8aa4883f0e2468f4411955e1dda206c0011d8633ac530437f86a20d641e983bb152d0d661eb83d5085d0d4e346877686a30d4c74d83d90786312a1a7c2a104ce0bba1a5c2ef13360bc2192c3bf1b110c8e4d78c2085970f9c2db418186460b2c0c0861a86470b2c19183cb07662a5a191ca8b077e30d218fc5531d510c5618481cd03a2251455742f98a1622aa058c0b10892228a111c4791165079e3218d5483b70be40f3417d848e13c205dcca7096501e641a87f90f7e1ea45238cba80ab088c181835706f6088c2d985c3062a0c0c18f80791dae08243c986a100a6015402b832513da05f471a832303b60d2c2d985c309ba0c0c05d890d11f20184480434b9c7e16ca0edc4e509d633d42ca81db0c122684253867f1b0d0c8e2d985c309de137420f431f82920514063822302863b2443e422384a6095c458822304a60c7c1a584ef0606137418885b30b860c8c00387f70ada2c04213809086471a64191434b8606050c1888e32863f095c1118253063d0cce04784d0863f05240a28c7311620c7a192c69b064a001c3504135826a1a84062c315060616cc2e180c4864b1a6c723890d11f223840d688e4864715b439d8204863f15b45a78204863b0cc412c8db2861715d42bd863685c32df40d58a5485bf0fac67b4015802a11a2168c01511010b3600a84ba856b005425b427f802a12f2139c015103d0996132827304fe069c5b28489183d0a5e64383a107dd0a1602d804d07e509fe5e9848916a509ce61481a717ad09965cc873d1729094612881b9037e239a128c8fb036e2712124ce2f1a29091e34786910abd024600a809084230d9455741cb8aee16c20e1c2fd0ef1016602c884b1149066e1a88411033620bc1e58c4283370f5c75b417594d62fd406f8ace82e703645884169802a21ba0afca6b17e20f2c5fa4137923a0c7a096c0d701b6038c51840fd8c5e229a069c85b10d102e605c8890817f036452540b98d56224a054c015105902560e683350a3e0b341034089814a0a5c2f982ba810f02e442b405984a2091c3ea401580b200543f7402d972e109200ac02d002a066a016c02d002a1202016c095015209243eb80a91db6205c0438275012a0924016844310bd021e0548edb102e13d422180870a3a025412487ab12661b543b3853f0fae022474940b585be0c7204ac01509021f9c054809508f627ec25286750c920b4204ac0b5012a05a440b87c1126e1f5a04ac0b5012a205a05acedb015300540694093809a04da00ac015012614ec18585671216024e054853902d2005404989b3128e10ec04387ab1d26147405a82730cea1f4a05ac51b0bba1d9c73088208153024c054875d06b602d40e6860d038502d6049801501521d7473e8bbd122a10ec4c5833304ea35e469685a112c600044478379041902a63e080a9012602d43ae86e7104e1fec3eb824b0646262c3248265138e04b4378808b0e26103407e82e104fd02d600a883281531f04054809306660d6c00a8275017e111c3ae8c13016e010c29d82851d2602d205fc75f002a21dc426809304ea00b421e885e816b262c5de857900860ad41428665098e0a1c0418b2e81531f0400a80a90fae25cc3f340a990ee0d64443409393320056049817510c609d41768175002a024c43182590cea180459b816914260b1417d80b30f560c9427c851b06fe084440b84af1021024e30487e702ea0d2c00ac7c104ea05d405a801501523b6c3ae8bbd0dce209c2e187fb138e1f5c40b86f109ea024c22040a9815211da00ac0b50a7600540b940b58c1210c40e58043104e14743e087e7017e02d41a782750fae09140bc843d02be022c22241cb886214743e087e71192072c378443182ea032c12c82bd0fce10f411f8b12817f10f424288170dfe02fc41c4189940a1eda0bac18902e9084625a8430817f050410886f50b1e1b1c05f431d863a389a216c5ed0bb622ea05fc51b017e10b2168c47f1d261eac48d8820812b1eac3eb80950fcd072e0a087fb0fce09941a688390fae1a1c168409582f208dc0e580948947271c10887de890315444044449898222a2172c44905c911362518b36885b1134240842c88ef0d6c19984770bd2129426a89bb0b8d02561948094822f144408b44c188fe02c20e1c33b038512e61188c76895f178c4fb4411896210420fbc01f03ed0ad618182b4890b1d3c048418d81f20632207c8d30225070e0a181c28457015411543fd837206dc54f43218ea22ed216dcb6d18ba1224628413f89de04fa115c751033a166c1fb41f59836) (q (ReplayFast.packedGroup 6 0x2e1c1df84c3098a0f9c5c280d915f216bc2d686190032003c00380531692037c56385430a82024420281511672078c68c81d90bd6209c5c78c69091a15ac2af8b93070618ec39682b30a8d078e4b2896d095a209c2468b9318ce22f42788b91082e118c159882282a30544717419787c211f452480010796364c5c241958c72065460e848d185506562448322827f033c66740bf868602440548509017e14bc2a284c3072e02a405f80910a1214bc2a284c300e605b412b80cb087228da05fc0911db6209c1b88327017e02a40b6825904ae065c1aa839b04ce0cbc173813f032a0b7c0f1835904d2109c14d8471192506561b8825904ae09e4764825704f20e640ca862505ce0cbc1aa80a9012209641338509027e109413385d70bc608e44468d8087371fc43ee879d123e1f220cbc32701223b6c1b880a902da096412b80cb0272209c0f2837915e22bb40cb808b01be28a43b8800518fe068c575419795622adc76481970735079608e81e50ffa1f7c48f87ca873728a45758379035e2bb21acc6831d9219b21a1c0a902da095c15e432d88721a72193c34301510b7e09c86831a2a158a0f1cb010e56011464940bf86f202fc12c81790fad02fe0f1809104b202a413a8e8702da3b6c12b80bf120a17fc1ac80cb016e2c1a05fc0910152096413a8e870002078c12b8371064e001405f845105be3b2405b8a2b0e2e06bc6698af6864f02a40b6832c83c70ddc1938259015205b412b816f0736215442781e3107d02fe0008005017e2bea228c0d501be28aa1cdc1790f610dde0488edb10710dc60b780a8865b095c06541e3811e078c6d3864a85bf05b412b80cb02da096412b82bd06f22ae416f832d16020e1c55980730376286a196cabd1926108c55d84e10c6a05fc1e48abe85bf095c0b682bd06f22ae41b88377120e242476d825905be324c211813f1a76178c31a8d2b15860d6433e845107350b7e15e8b01156606ec50d82df037a2afa0a7c1390f5602443fd834d023a053c29888b30c1204f405b80cb0cd212c45788439091e05fc410414f81223b6c41c8505065a1fec4e386f10daa053c08e867f03922db467280e10fae09645ae44a7878e2a9a252c07303011146490874d18fe0602179c63b05e5070e1848e4f038510ee11f887e83432f7460081a117410ec61d885aa859b0ec4166438187620e021c1c3b107050ad61d882b484ff0ec413f439d87620e721e7c3cf10210f461e88810879b0f344084439887220421e5c3cb10210f261e4881087ab0f5440843c5878a20421e1c3c310210efe1df8810877b0ef440843bb877620421dcc3b910210ed61da881087670ecc40843d987b220421ebc3d710210f4e1e98810832709540c9409b8b3e026a13cc2e704f1072e2cd81ca85bf15d416f42f985f202a2072c0e50151064e1ae8192886f091c65144338dda3b6409440338aea00ca043c0b7010d0f1e1e3881087f32fd45fc861d17ed025e04b8489090e2d721fbcb59012e122c6044147828e1424278853319950e6e55c8ab503622afa0bac03f02e105ce19b8170825b169c02e89a681af04b406b817314d503760ba80dd1d45034606884b71c022ae2192c24d049e08fc44140f585de0b8c07a431f886e04a20cdc5a70b3606020bec43b102104a60cd83f9102103d607a86290c4e2fd207acc230c5a2fda04dcbb31ad208ca033c39b1021016e1b1859f09320ae41518df2807f00fc0338363015214cc02d837f0201016e02d807a80cf019c408803f074236dc07a809b01520e7c29b81450a12130c254810707f2058c1c48415094205f204dc0f500ce204401f83a107c212a404d815f0a6e047c0bb40f5807e182429b881d0163047c054403f8162095c094803f01ea074e0b580a881eb0d8c07a81770a6638ea058c129007e019c408836301521824299816d02d60bbc1718ec9156e03d40808d191a36144c2d6819d11ee19fc192824d016100fe304867f015209540e68165014600fc3018067102214cc0b1817f065617fc731416586c608846864129863e019c408816502520e2c18783f082530d8c1fb8221025e04a431981d287ef204429b816308a60c3c253431f80ce20440b28351061f130c05441658a6e0d8c011811b0f26040207acca5130e029a033c30f00cd03a62288b9680cf019c054816d05c5019e6b3806681832b740708c2680cf0c7c033816501d203041fb40e9876225da060c3b101d2038c06e89d7018225dc21d40e981860ec44758a7901c2288c060843b196210ca060c0c101860ec40a2802f0836004c4bb8453089e1154074857501e9037607180dd15b10c9661380e315050c7e114806681d31b3419284a51835019e0af82e300ce0ec407482b9076201cc177831e81d303a425dc533015103a6033882704aa0b8c17780a900ce0d8c0808987194a0ec4039860902d619fc0e484bb014e12dc613406781d2095c03382e385c62022033c3b101d201cc12b82ef0872019c53c44bb80ce28c225bc0d901aa288a21dc43b197e29d41df8c14896b036c0708ab8863f04b41fb40e981d20c3e177815f82da02a2074c3631c2a34340e68301061e0ec40398129025e074c24c80a902da03a4099815e81d336e425a818101d2241418f44b596023b421fbcbf514d60efc5f9415f91b204b4017815e86a30fdc1a888108967) (ReplayFast.packedGroup 6 0x33cc38c81e8802f005c00cc23505c6037200bc0910242006417180e30122048c53d80c3014229d409486d100a603ac0f1801719a23b9a061c24d047e1f82050c41502460e2407180a114f623ac075807d00a6004c0a3845501ee114c51f882709162a0c63689df0d09014e0718a7b01d6048c0298057018628fc1a88a7702e212240528827007214bc4b08216803302440758123046a0b8c00c812107ce335431b8059064a029407680c302e1006604880eb01c6048c53a81210986209c0ad805300ae054451f818114ee28f42468a830cfe33742cb8039122a16c470286091502118c00c415b82420284075807d002603b47344121985e05a2076c0eb0246130c0f18059122a1ddc118860d0422374c6f640a181460284436817500b100de0708123046a00dc1f681ad096a012c2148ac9020608c42c340378122036c09181af0f26008c6db8b1d14a200dc028804d02a22c3458c8aed15ce164c24480ed0f1e209c39c84ab1a4a1d5c090829b056a056c58b846102e20e245908c95014a12b402c41af81c212d456d8699009636ec0148ac515ae117c1268802835b0fb406d879300462c7c52881ad1619048e091809082ef0c2c762412385c601cc11a812305a205a40e6824f02ed048e1718073046a14240d78059064a07342db835305de048c12780dd014605c40a2853300b6339c1a88181082a106c602899c84af02940b8424f8512029406e41e380fa031e01f80c6835f06bc0e3c24d048a1f320d7c23505c601cc0d782e901ba02942f58981062e03ac4bb81710a660e5c53c8a7711d20eec1de83b314f629f453a89031d4906be11a84810b2a16d41778940832f0d8c2998da881d708d40754123846a23641928059039a048c0b88165814a0242091c23506c60594077c4bb020103ae17782e301ad037e1268850817b2a6c1d98aa281570d1417c40718c0208e2023c2b9030100e602c860910d90066126843a802f0934127889c802b007452480171706095c00b8b83003a29240238b49007200f45c5801917261c7400a82ab170e01c4166875300022f840d7898502462dcc59c80eb01be036402e8ac715f200ac2394071807a2e2c00e80ab1491006600e8a49007a2e2c055801d1492005c5c181af16e6165c01e8b8b12ca25b405e83dd0ea224845c282cf003201c45c885730c760ac40778b3e817b00f45c58047169202a45c3848904b2209a00bc03d003a29245c5801707b22e34055c3cf170a02ac6c98b86802f02f459c801d1492005c0558b87007a2e2c0cb83dd170a000422f8291080e0c8a0cbc01d01562e1c0238b49007a065c134871c832f007452480bd167202ac5c38047169200f45c582cd0ea62f841398d70817b00740558b87038e000413481e308b2007452481c701562e1c05e8b91052a065a05ec01d149200f45c58b8d07b2011c5a4871d059a1d4c3c18b930b1202f4139c2a50641078e00e8a49007a2e2c0e38b8d07b202ac5c3827f0eaa323445a8b8501220e1c1398509003a00f42a2812d1769071e01e8b8b003a29240e383d50001071e0558b87003a292401e8b8b07ba2e14000801900e22e440e380ef88b203ba0e3c295003a29240cbc0df0e622b1a055c047169200f45c58489012202a44f48826808f00745248001008e037c5634047807a2e2c00e8a49008e2e141e78019015603be13f8755191a11ec1c040ab807a0acc5c540478122011c5c6801d149200f45c580ab07862b345c340ab808e2e342ba801d149200f45c583dd070e2e1c0558b73035e2e0c0cb8b93058a370417782ed0ba232545c880a9104205bc23080ef1671065e00e8a49007a00545c540ab808e2e341ee8b87003a292401e8b8b011a065a023c01d149200f45c585a9176a071c0468b83172635ac00a8b86803b01cc00e83df170e0fac5c6858b015600f45c5804716920b343a98cf105bd011e039801d07be2e1c1f580ab008e078a191c697171d0b7e055800100e60e74215804915f22dcc1188cb48567116422f8d6516710a6e22f82b4803b02ac039803d171600745638279170e0acc16f829b0e710b7e000803d17161e3c5a4842b12fe2be2159c01d158e09e45c380230b2629445b9427980a236da00ecb8501560004039803d1716007420482b315f2012c13c845f1b762ce213cc27905690ace000808b0db50a6e3ab82cc852309fc13cc715070102ae23f800501560dfc5c340ab88fe001401e80ab171509a66be8bb4815712240558b4884b311e414841e3807a2e2c5c6858b059a1bec1ce407188ba01c438a827e832f00545c9403d83c600f45c6819707c62e1c2c580a9098600141f48b8504b200043c98ac70d7a1ca430986d316e6012402580690206376c109816d1b56063a12cc1970152130c01e8259000a1b4c30f42599706292401e8257838e2e320f1c1e3007a1b4c5da41e39492000406c8af8832f065c01e8bb5007a2e340cb8a49078a35045c34197807a2e3400083c9077a2e143278b86807b00f46918a48807b000401e80a90a8633d42b8857313122e3c1598621106900f606f8ac7015215042a181e3032e2e1c1df84c307ce036457c85af0b5a00f44bf8b48807b2e1400c803d12da024412b85d7082e209c21b848d1725095e202807d170a2e3c2b586d31a1603241c18b73007e084c3948593054a184c0c741e3832e)))) (q (q (ReplayFast.packedGroup 6 0x5ac6eb409f904e04e433f81948113027c0448090813f027c00c41a984ca06f40d18b5481d7237c47188fa813f050c0e6835d06760a1c1b882f101d6027c01881a9041e02442f886630eed03ae1b882f106ba0cec0a181af01d6344c18982d2835f02a41b8809112860d7420880a5028607341ae833b050e16742ef8434835b07345d88c8483572d1405441a9934217944c9418b835200540c588f68353173c0e089a88317068c0dd8a5a8313187c7218e8e82f704a40bccb01176905d621586d3162105be5e381a514d9021602b8cac80fb021403e8c9282db0f541dd83c71509048e091816d13fa0f64478416d87aa0f4c47c4123824623d2072c36701c905a60e689770465059e5678bf501aa2c420a7c68d0a7213c204bc09707ed052e0a5814e82bb12345ab415182a22ffa0adc693107105660ac8c3b150e0f0c618415982b20f3c1dc8c4882b32a4c1da8a9c829f053c61f415194e20ee4601414f989a0ee4550414b82960ecc1df8a8c829730dc1e58a98828f0d3c178412393f20f5c5044121824604841e583c914f9048e60b8a7907a2308a090ca7507ae306208fcb51148a06945aa406f80de313c55183b91881043e21e870081db317c1e58aa8818f0f241e88aa0817b0f2c1ea8c44811734b4697406f80de30e41df8a8e80df0f2c05e406d8a6a059a033c179046e0ab2032c091015205bc036816d017e3b6c03788270c120af406580670f2e1f0c3d9850500ca1ec4063823b06590196304809102da1ecc45986a30bd6218c03284af101e01c40c44067812202a4036806f027a142441388b3017e05bc04580c70992019c03881df08ca178c1c6810f0c6e1214720406780da01bc05480bf0122209c04580c713ba05b430480cb057a3b6c0b7813903ca019c57740c78122142407c813d096222cc33486050c0218241ad85311db605b40b78369095e05fc038855f086e031c69d832f15f9022e048816d0c12032c15e813d11660d6c35180bf0bd6218c24080651b36348c25783e111b201c45db805f05da04d414586b280df02a40b687c1012201b40548827107602fc0b6816f06ee1eac0a7840b02961bc436a864b0ade1f5c04585eb090201bc4c08e4681bf008c220406d815205b4419816f023e03b4036843f0fb21a7c06f883a81db0764054816d023e20cc413852301da092c21f816f0d3e1eb43e1808f099d047e419816f0f561f040368505016e10fc4a687d6822b06ac39b86fc81f33ab405740ed907610fc0b780df8f821eac3eb80b704960cca03cc5310d1a14240a28b371cda13c424986410b3a39a46bc848508ad01b607385310d1a0244284817106b622cc198859d00f203b408f84c5098601b473684f101be19042ef40df8a621a3428484f10e56319c320838901f20562036c06d01be20ca036c4ef012214c408f850906f211bc212872b03f20fa41f3806c81db01e40738171116616743518d7900c901e607381711166167419886a3012201e403285c30bbe16cc35d407982e2094c4b780e7116614c40488915023e130c076805505060b0c76b808b01be01e2076c1cd066222cc346893b1a2e079a075c1cd06ba0afc08a40e781222454584406590760244032895f01d605c4073860910c602fc06582bd058612040398e8d0d65039e048883b0a620194021895f0cee19cc07380eb02e20cc415c831501da102c10485b70f021292076c25306f2062c0fc82bd00e616dc38b40eb92be19cc33b80430a620294073c5090a8a10d4264406590760244298850901d6039c0b88721014a1514211806508da2b941778073176e298a073c0eb10760d6c07688630b6e20ec2988bb700e602442848545040a039a076c83b01d602441bc82ed00e62edc07680cb057a1aca076c8b30a1214c42a28d9b176e01cc1ad817b1d1a03b208ec2bd11f903b624080cb01ce348402f8d4e81d720ec048891506ca18240e6818702e225bc129833105760824045807901be0a2c17640df8b66188c31089b8818f037c06386950f7a1f0c17287b4818f0d3408e80c681bf1e7c3fa87fd05ca1fb2063c15d091e1bc43e887a51a92208a060c5d1006d02861f183e114c5026e17e8dae806f0d044044027849a202200cc7210121005e0548027002e00dc00c8db701410066177801880a700e406d82db045e122c2438b688073014c01c848b091a2caa01cc93115dd006600b804b006e209c01382e3003100de29781230986110a00bc12301d6031c1778027002e209c17180c0804f0bbc01b8017004e0d9411a8039039a037c04d882701d6182417180dd14f2306c4bf8b61091a309c66e8cf50da617d206fc03701d6048c063c235098608ac1778017035100de01386090072073411a83650c1a333c34c84b91ade0ba46fe84290f2601bc6bf861e804f00e42988123046a0c940bf80c70206009c06f82ef05c600dc58d40278efa0bec01180271b06176403740c78a622edc091817f046a0bbc01b81a8803319fc00c8b2301b6309a060c67f0032309a050c2e305de209c33f8019018100de17182ef006e005a029cb2d166a122457a4019849a112200bc019002e0484048401781d6006400b812300a60244262838707e2015c03e80c70191014e0758123002e1314283801900fa08d402c8091070e028c1f886d10252015c44d801308ea113c3ba8ee3028e) (q (ReplayFast.packedGroup 6 0x43c0af80411a521852087c6f9021e05c208bc49f008e08d459b823702e20bbc18382fd042a111416b40c5808e037415b80af022e34a45dc8221018a2c24097c0bf0c6d045e0af810f82c2031617780b985c60342057c04701ba00bc1ca855719fe285c20a827b021a127c057864703c102be02380dd15ca09ec1d48a17082a00bc1ca85531aca0e14223810d021e02e424a8143018a02bc0b880bf01cd02e6189830d060a0a8417682770172045c1bd80bf1611045e17682e3113e278a087c12f02be06741778242821b011c26440dd99b63bdc0c0407780ee23ec1e488ec80ef0f5c1e589ea808f011c0f28064808f078c023892d03c60374178807702e20cdc08682ef04ce196c02385b705421974038803680ef011c0f281e31db2078c02385b700ee01cc0878117166e18cc74685fd004e04ea08bc0dd05e2196c01b410f81ba0bc432d8cc1166e00da06ec04700ee078c03981e501ba0eb40cd8d2f0b6a01bc4c8857102b6018a06ec1e3008e16dc03b807303ca03740be86af05c6099c0a7817106be045c661810f0e0218243198dd910da05420a7c1e30f121654697411780ee078c03980dd02fa1abc1718267008e16dc0f2835f1986043c38086090c663764436813a81bb078c02381e51db1011e0f1807300ee0794023407783ca019423581e300e6077c04880770cb6045c223890f02a60bc4357877b01b901de048846d00ee1c840a182ab08ce079401b868d03b20bdc05686091ab101de048838d0556079423381e300e6077c03b878105e200dc0b88145029e2cdc1ff859d047202b4304819914c501de236846b03ca07ac177807708b60cd414e8307062200dc159c1d900d907ae048838d055611b4233846b04ce0acc1508b01056a1ddc580801f03d6120215ac5d502e10ace0ef8303006e07646a28238855b29e453b83bd14f90aae0f180c683d73ba458089f103d60a8e4308170848701cc21c88988437061c3bb4211819a1a9412141c1827605420a5c1c1036a293209dc13b07660f2c537413b94da0efc5fe40ed8d1a13c46a28865047202f61c4842280c7018c0a580bd018f15d449540bd80c602f454c8aa1077a2aa205ec0bd07ae0efc62a40bd98be0f1462640ad80ca1ad2031c0630436031c076406380c6086c2cc82a319623b640f380bd03860acc05640bd86fa02f425340ad95420f3c56f406384360df409f8063035e3b640f3821b0556124427885990b6e34846588007054635041be813b18d2084411a80bf06e20dcc14180ac842332c42cc8ed900c606bc0f3821b05561244278813b055a348415a8211006d0ad665885991db2018c0d781e704360aac24884f102760ab415182b5057a1aa401b42b594760f2c599413b801a04ec20142b3835a063446042ad800e00345de8915014d0aae47f83cb1405086e6a082ab055a26941e08ae5006a265c10d82b8855b0ab4155cd4105560acc6238bdf056a16642da42b58aee06945d142b385562a3455482ad8aea1664156873507250ab60c685751db232c40f38007072a07940e142ab85562a341568aa707a62a82156c2b903ca2b942d48d4113490aae15583d907ae316c1eb82b903ca2b940df800085570f5c61f41d586ba075214dc2f10dbe0bba13dc1df031a285a07fc27b01fe0e9a13dccd9071e09ec1c885530e6a0d4214ac18d02db108427081c282b305640b68159052a2a241d98a94852b05641df83cb186502b605380ad010209ca148c1e7038505260c6814919050a262bc8c94850f103421880d501b2289c50e81a7143d05ee436817a81533a2c697407d80fa02a213fcc910151065e0cb80a880e301c4054407980f202a2096c12d015109ce39580a8847308e4054426988ee02a212cc41f0151093e18a80a88447088c054424d939a02a2108c211015108fe4e580a88477273c054417f82fe02a211bcaaf015104f609e80a8846b22cc054422f8f2202a2115c8ef0151086e63a80a8842f3b840544041808202a210acedd0151083e4af80a88413263c0544207975a02a20f4cc930151079e29780a883cb12fc05441e3898a02a20efc5070151076629880a88387151405441af8a8602a20d6c50d0151063e28580a8831b14240544187815216ec11c416b8a8202a2085c0a90b4214240ee8eeb0abd03fe48280a881e320843d580ff0fdd02ee5378a5b009301242c9818e811302a428485950ec631a43084031815214242ca80ba803300c400c405184aa039a018c089030e0cec02881cd00620d74424810a806302a4044837102d6061c19d8051039a050c0ce855b01e2086c6d28030811302a41b8816b0676050c189868d061a3694044418780a20cec0a18191003202444a181c301cd042e6f286c1067607340d6810b081d02260e6893f0636007c5b8877680a302444a180e7015202444a181af00a2022419d81430d1a14c449d8187031a17c417b831e838702a41088c65127506be0d780190122073419d80a50063081c01881ac835f06bc00c86510152006412a81af0b6e131419d8731039a1a5c10741af86e20224174805114c61e040fd81f9027f108c04840518152014403984c51ce60062028c0a901120dc419d850d028606bc0ec8827027e09541748e39119a014409981951822039a09fc0a901120cec0e6816b027e05940e141d98152143410a41af8152) (ReplayFast.packedGroup 6 0x10f401286b481ff01ac06d8075008a157c2be842302760c3c6b483af07c61604101812504e6100427789210282075c7438ec906e2074c12d82ef11fa1d0425780fe8283011408b84810c2104ee14b8140808b063402240db831a16641ee85770abe01161ff8c69008a07a2042c4e1016101d603a80db010a01aa06dc06b07b60f8c1878bb31d1e045c74380db04c61744098c025006d036e03580db023b0c3c032411783f63ac206dc075010b04a401d838907163a3c26c892500ef36c4058406b810a05646a0807700d6047474780bf040a007c06d81290932001c00782b9031a348424b82350dae045a08ec08506f204740038498823b021403b806b02b204c46a0836f02be05a4065811c826301dc04280db030a31bc2a9837107563b24211408580ee056406d8d4100d602140cf8d211dee0b64171812082571c840b8408581b602140868432810b079c03b801f05de0bc404284a1026205240b881090255021603b806b02b2036c09482ef00d604ec6a08d21053605dc1af80cb023a255c12d407782b235040cf8d211dee01dc0398a1505de0a6c0bb835f02c901de0cf815f1a4208d406d8159029e35040c68073142a0aa42068077092e02142188379057a0d5c0cc859f172e04ba0cfc0db02b201cc09441999a82167c11986d705610596065816482ef0d7414d414f9a821bb45d28b4b021a209c0a78a530222122c1e683d9152105662cc85b50aee36d423e8d41087217f206dcd930cb2036c2cf815902ee35040f041778b062b9426c843482cb0af42184123974a348414840db9a8219644bb88fd0246160c5da80db0819048e24c8007001e0ae40f38d410cb204541ca81171196079409141598af6060a0a8c40d176a17e431582e0828336dc094413f84a20dac01e81c512cd04e609c8ecf002a06ec0de8a72827304e45258015038a2e6a09cc13914fa06e45354139836e391209bc3f102b1043e685810f1d91047e718862d0c522a7a08cc18d048e0ebc2af800f07fe3752088ca53023e122c5568bed034a2f0207fc859010e1a9c4294033849a12ec0b884ad067e267c0198177042903ee032817081db12ec05840c9819203b459383b9165103b61df83cb1649032651b8a35076628ca05ec00d195d02e609480ff06a102ce2158aec8103189c2b2854d076101c6012809100bf12b401b4025804a020405982eb00be01c42f180908167009402f86090c621814317818904de2ecc67e8199030215ec038402580be07640bf860903c60c3c0598b3706ce18c411e844d0c5e0a2405c8071095e15ec2be8181004a0a7c16281030201009630081d3004a1e8c75f801102a102e605c805f0166074c04085c30c120b8c3eb87ab10121f9c04781368173076402f80b3166e181430081e3061e0d9c0a285eb066a2fbc0368641039e0542059c1e3061e020402f86090122178c2f585e700e2209c3e082bd09460504638871f01661f5c3fd88090fce20e474482a681670d1c3eb895d101102060488065061e04f202fc609016607642d780710e9a05fc02f81d3166e0d9c319860105e620c445d815f05de0b8c04081011cd2383434c81111d3a391c0c540819b06088406b405f816616bc038808100be0194171405f83b202cc2d78071010204e402f80b905de2d840b881ad03860fb451f80e30c662d5a05cc0b30b5e0194040c0dd0996332202fc0b30b5a046402f830f01ba09a433881df017e332202fc0b30192019405c80bd0232182405985af00e21d342d68091031a04f41398c6907da0f846d281710102157c02f80fb13dd032630480ca817b02cc09f80b987ce078a059c60903c607ac0b280b3019602e406883e9027d02e631b8165017e180404880bd04720b8a059c1650c6e078c05f81d902fe18240a28b37017203b4171816503b202e40f18b37028a1814187860902fe18dc07686810c76111c0e980bf01660d9c0ec80b9020218dc30481e3035e1a3459b830f02fe39a463383f30192012c3028165028a03b43408643033e07ac0fb8a62817305940f581e30c6e02fc30086090432024412c8423196a08e41f480b882a305140ec868d0806054210cc637017e182412d41658c6e02fc304816504b503ee2ab845504e208e407d416582ca18dc05f81710c6e07b40fe81f9040e078c18786050c0207640bf868d028a2cdc1b38d5b0566190c2ff8e7b0abe362c2c288c083d718dc05f860903d608640a2825b03da0d2a10cc6370c1207ac05f80910f8205c405288090fae126c3f341eb8c6e02fc30482ef04b601c412c809081db0d8418781d9020206bc7348c6701d902ce1b381d9020202cc0f5880910721f5c37287fa83d71e6442382191085078e09e8090836712ec0b8414f94a6053c1ec811e833706cc0cd41e188721032054c08b0ba202a20efc6370b5e16920cec67f0b3a19ec32182d2815702ac13f419b924e293a0b0c3fd14e206fc605415b828a050c124415388ae106a0a8c1af09e1053e5218a41079a291209dc1e50251045e1ff84010abe0e94009410f81960156198805504a6043c34b8e4c821f073412983570cae1a5c2f040dd83ce0c3c0e140c58bbe085a057c2ad015e306c1eb8c1e815f0f141df8c228083011c06e8ae5056e0104086849d072e10e454f8001081a06f416082ac8083011c26480af01ba0adc0238117018a))) (q (ReplayFast.packedGroup 6 0x65c0808d8302360e2c211801d0c12179c01b401d84c6096448a821a803708a40014019819e01940018e390126006c00880190046294402288270c12089c0ce82d905c6007401480b316c100a624681f508562c8a00ec1c918410066001807300520fa421181e909c205c43b0800312f601cc1f4801d008e006c12a81cd0bbe17cc0ff80191d163b0403687768053000c016831900520a5429e8216808b095c13140298632000c1298085005100b60088003003638e4049807307de32245288389104e00b44bd84d900ed006e001801b016207640288003003601cc0588379097605c403882628037000c1bc801a805307a41b88ab6803b13bc23782728037000c3b9801b05e20bbc133835d00e60c3c1f4801d04c618245cb867b12b6108a00ecc790bbe384a00dc01b05de15642a9823900061dcc178826706ba01cc1f4802303d213b4060836c80370bbc1788267023616744974003800600a4008807314a201a434c83e9071201344d089df006a209c00e801b012d00d60c680dc803b209c029801b83aa3732001c073002201741f7830f00ca01cc008805d07de0c3c001842300461e4c6db8a5101360a14195801b042208fc35a401b85de0b8c00b8bf3162210ac5fa400380e6004402e82130006013c13a806b0f26012c03e8035085236ec04a861f04da0bbc152801b06720a3c19584050bee01642b0801d008a0084394872f191a184c3bf876f0092069c5e88b4108c60202024c049180d006e02e800300d6012c214861f0f2607a4276807d009e00d404a801b01062062035c01100ba000c027809b00d60bbc1ae82670466073474f826d013201a46db81050af2268402c80a194ca03542158ad0813301cc02e800300d60bbc04d804f031a0a1404c859d0d8a2e5c35a406b8006017430f8e9f0afa17ac4ef80e6809f0bc40c44003803606340278db703d21384369806b05e21abc05080030602235c2f185f100b2059a001c18d00e6004402e83ef009e0284178830f1b6e07a427684e1119a05c40808d83011a000c16340a185fa0d8c466817080d7013c6dd842900d60a7c14c857911ae09044fa406b94a20424177835d058211a2024c0491799011602281a080bb0c6401880730ae2055c1f680b0806326844ef803080770c9404b403580fa31ca016c265005a06f40d88b7b043a2dda016c02d0352068c5f3848917c500b65dd8ba909122d42008c06b00ba00ec008802d006a167c32c83db0162079c0968d69050d0186076817080bb01ac01d8011005a00d40f48cef09c213b402e80b10b4e0f8c05080ff05de0bc4164807a80bb01ac01d8423002200b401a85df00ba0a541f180a101fe049202ec18d01ba2eca022c1a7178d00b62cc83dd1afe108a008c03b00d600441ee83e10529004601d806b008a0e24009839f0b4e0042009c18d0abe0ffc016401180d603ac0228659006a298c17882ef05520e1c1c4803b07b608ac32f838b031a00446d881550232168c1d18d9702e20d7c093829a802301ac07580450cb200d453182ef05e2099c03a82a9070e0e2401d83db0456197c1c58413172e168c1d180130022115c17b84bb06920a6c49783091bd5004e53182f100ea0aa40098d9700ba06cc17b405d85de03dc07982ff028d011601d84230bc6060a01dc27900d600ec03080c5008a017412d80df02520e244d040df808a018402e825b00d600ec01280c5006a011c1ed830f1766298c17782f106ba099c2e880df1b5a268206fcbb30cbe3a2c21e83af050a0b7202ec06b00c20314022803500ba0c3c5d9811080bb00ec03080c5008a01ac0948389134224840bd403b80d600d402280c500c2037c131803b061e2ecc03d403b80d6031401a804500c2037c09484150712041c1318139031a04940968bb300ba169c49085cd041600ec60281631a1638a40b8412584c604460e38bb481bf0f7c1f180de80c309e403580c501d600d4030830f1766298c07fc37900f503ae01280bf0b3e0cac3a24061818a011401a806b02520e1c1c4841d0412197c0978129083a08240c6837102be3b2405880dd025a326c413835908322694030811081b7063406d40c580d60f742cc818d018a036e2af8c690bae16c2062c3e107ba028e2b88216808b01ac02280a30b320f8406240a384f2011401a806b031a04a4023830f1766028c63480db004a081c2cf855f0c2e16144d685fe81b701d453182a900f60de40f681fd10320982051c2010bd601ee0a8883280eb03ac3a18967034a268a022c659006a01ac1ee818d014602741ed8389082a00ec5d982a9070e011402b83a30abe04640e881d900ea0a0c18e80cc80eb12ec12b40458cb201ac1ee818d014602741ed8389082a01ec01dc1e71c560e84123844a806b01ac0c6801f008a0e2c58080ff082a027401a81e70742112a01ac045160203fc0f88ee900d6036c03a80350f02265c01d801f0b3e35a409d8721024904ee24083b70506088c066412585460bba07fc045160201ac1c48125074603fa092c18d0abe177c77540ff808a01ac06d807507160f6c6a780771602265c3c0801f12a607cc39080ff06aa0a8a07fc36f05dd01162cf806b008a036c03a801f0abe15f42118273040613bc09d830f075e35a407f8bb3024a0bd41418818824b15f42118285061e160410181251d0e3b241b882ef0132) (q (ReplayFast.packedGroup 6 0x5600e8171012212b401b801d1222332434681d9004a070c0868043003e125c24c80bd003a332401281d903860434021860505c60bbc0398021002a0482010c025003a33240ec81c3021a010c00f81230932001c11b830905fa18143468911092e011c0748ae509661afc3c3401f85c60bbc0128073003605f43028d90803b01940658091006a01cc21c82bd072e28da00cc0010121005e724828b1a61005600085570b69004e2d680ab0d5d004604880c1000b17ec419400389d607ba000c0110006000400289350006000400883510b6e00160028001000600440098351026e04f4019803680270004076818d01ba0004008813d000a004c17182ef013d004e000800300220d442d681370aea004c0d58005002a17442bf80b102e2369419b84830db9005600080b100060044000813707160fd400286af05e204f41a885ad0cf615d44d0882702e206542418d9d04b6062a002c06503ce02c4000c0030022005c0c08001061e019400080170006006400f80150042001403d812b160100160018017003e000400a80050712006400e89e11a02170417782f102e601fa010c001003e001417782f10006005c00a801d07120f94571828d00f60fec03f401f803200041c480170006004400f80210336103421584311342032a010c01900020e2400b89a103ba042c31b825704b5007e0008b01040e04c200cc0010032009400f8b01040e00da00fc0170002006400f8025097605141c4830f008e008411286c1021609f400781528043005c0018a6301820bc200fc38900060cac240863710da07740bc40198976000400180170022144c002801505de0bc41af80190202007c58085d5085d007e369807a803b007c09f40198976011c0018cff0582049c08a81488003000c00b804715ca006421c81610001006e17182ef015d00660238ae5021a006c2d080188037005c00181e080330894360826f0c2e001c2aa8394802f005c00c80c70d2e000c00880170042006405f81c1008e02a40378edb06e2057c00d8063084609cc00e8693021e10041b780c9010e25f476480a70056008c1738e9115a5008e05b80d28043005c00c810d0036000c00886330b2a16d46c885550382007417782f10086185c4d681c6803b05f4014814b036a00041d98a4e802f1ccc2db82cb003a001417780170586083a00ec11d0b6d006e00d82cb0b6e072c1878065002d006e2bb892b00330f9c00d40178022000c0c08019002e022200cc4ef0d2e09ca00bc0150006001417882ef06ba04541338c790022060400b84231a6217f41098137054a101402c803d02de00843948613017620cc0d28621179d005e00180110d2e060200ac00505de0bc41338003031a0984131835d044a24441b6801509da07a41008272802b09841ae826706da138c03a82cb038500160018005002a09841318225002e0e24393820514c601d415f8780802f00541308263044a20cc0018117087e226200ac017000a00740018011003216840c881350046006436981cb002a00a60db80e30001005600a8a2f037603645fa402383021e3409c401d800600440d5893500323614117830f06ea09f467a810b001e06043618152802f001400180110356063400b86af106624d4187801d0046361467a811e8047005c357818d000600440d58005126a0c3c00e80190da622b41ae822d04ce064409a831b0672008c10787768047005c357818d000600440d58005126a0c3c00e80190da622b41ae822d04ce064409a831b066e168404686eb02e10076133826104c60894113821f066a0b54169859d0d8a1d640ad8d98802f000c0088a7714f2005c00c86d301ad00667478a190315005e130822900310016171800504c2005c1314019885628c200bc003002224d41878227044a005c53187330e4e337411b4017800608a40fc80d0800b0b8c002801717ea00445f98003126a00641f380310aee05d40c5401997ea05d47474005800636145db8cf51d1d000e0088003003212ec039810302be001408082fb06be007418782e305de209c33f802304c20c945f9815d17f5008e00c84bb0006040c002810102be0bf417d8db9006d00760768018800b063403980dd003212ec058800302060134214800500e6006408d838b055e108c0af801107da00742f5825b10da33f4050820c803b01cc00c800302360e2c15781e907fe2d1c06640198032007400181031c7201cc0118029008e0fa40b5845719fa00b405f8371090212bc4158ab7000a09b415e8a650372038455f402d99fa040c012818d02e2050c6a286170aa600b4240882b10da0af4532402d84b618c405284228053006400e88271c72024c001810300e600940088ba7057a00e2011c3190035007600c80730006004400e802307de0e1c71c809308ae03ec0c68143104e0dc41308325012e08bc7334023803a006400180471c72115c0b58023005220cc07c818d1b0a03346a28239044603d2014c02300060064039801d07d205ac419818d1b0a033412780290446260c6348238805305c407a818713a5008e001801900ca098200ec073063206341f6816d003a0fb400c80b103b2039c6e082af000600444138ab704ba0dc401d401d87da0c64051401b8b5a16bc06d401980320c3c039401983ce02c2001c18d00e603740018073003212ec1b1801b02be) (ReplayFast.packedGroup 5 0x2847f00ca001c000800902e1000600487ab002a000c0068b371012071c33480e501221f5c3f7843f011e02d43fd8673000100260e987c1002a001423f801b001210fc1b880b7067e08ec06180cb01220cfc11d8915001e2c4a004c3710005001e002847f0035001641380050032155c2ad855d0bde0042002c017000a209c0488007003a24540048015038e00d4001804301ca002c59b801305d604cc114842d07f1007600480070006136c59b4007831e001a004c0150122000c3e08043068e24545ce8c710e3e20243eb895d12e604cc13587e6800b0054048891506e2057c10485c30f561f5c3e0824b0652023c00481db11e5000e00180048037000c056401780061ad200ac0031065004e00180788023000c307400f8006097a003c007038500360c7894e8017000c2db400783ce0194003400984962d6a003c00709760764048805f02e1001e0ec8004800700443048007017e0d5c048818d00120cc424089b7039a25bc4be8055013a08cc18e80fd065603740c982930502005c33f80028013001c0488065006a01cc05f8439001229c412287d68013001c0488065006a0e5a003c0150022001c00582f0800f004430480370012001a005c607015500262e88090800f00340038009097605fc00d81130d5e002c0088091001e3a1c0788b3b147a06fc5a1400d800e002425d817f0016004404880b107d20034007c25509010036048801b156e108c2e185e7107220843d5814d0fdd002e00d8171001612ec00385af00221824118862f1342003c006824d006d003600883630976051400383e7002a063c223863d0cde0034432400f800e00442d6860905e202ac01b400d807e108a005c6330016001c6918091002a004c2e882f101ad002e00d80610121001e00d801100e6001c0b88363001600340638136801b2b34658805701dd002e00d817100e6001c25d80b10171001e00d8171001a001c31a8015008e111c13f808a800f01cc00580070022181c6c881c7038100360088363008203bc1188007001601cc0c08b0103c1002e0868011093a00241b1897701dd002600d8170800f006c008801d001e002c004800700220954023800d197a0cf40178dc8801b004412a80730019003e0088255008e01cc259800d804e0702003c10d03ce006c008800d001e001c0b88d3d02c5007602d81708037024425680158022182401b4011803a030c00a820704b6006c0128010803701cc1cb843914e1004600e8015040e096c00887e70fae1fbc17886af00cd005600e8091006e005425d80b1031a00740618025166e01cc08681230086006c21c82ef05c618cc5fa401d82be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23641 : (runProg 6 (evenMask 217) (s23641,get4 s23641 0) p23641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h103 h104 h119 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u8 := (R (R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s23641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5003 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1137,(R Z6610 u104 104),Z1137,Z1137⟩,⟨(R u109 Z1906 109),Z7646,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u119 Z2815 119)⟩,⟨⟨(R u65 Z227 65),Z5537,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,Z6836,Z1335,Z1335⟩,Z2191,(R Z3049 u124 124)⟩,⟨⟨(R Z481 u12 12),Z6018,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1486 93),(R Z7087 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2337 45),Z3506⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6374,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),Z7498,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2557 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1179,Z6719,Z1179,Z1179⟩,⟨(R Z1972 u104 104),Z7703,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u64 Z2854 64)⟩,⟨⟨Z291,(R (R Z5740 u60 60) u124 124),Z291,Z291⟩,⟨Z1358,(R Z6858 u104 104),Z1358,Z1358⟩,Z2230,Z3209⟩,⟨⟨(R Z534 u12 12),Z6078,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1503 29),Z7125,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2386 45),Z3615⟩,⟨⟨(R u20 Z990 20),Z6426,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1800,Z7525,Z1800,Z1800⟩,(R u119 (R u113 Z2614 113) 119),(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5099 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1209 8),Z6769,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2043 8),(R Z7745 u104 104),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u113 Z2933 113)⟩,⟨⟨Z340,Z5812,Z340,Z340⟩,⟨Z1394,Z6896,Z1394,Z1394⟩,Z2270,Z3320⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6146,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z7215,Z1553,Z1553⟩,(R u80 Z2468 80),Z3672⟩,⟨⟨(R u20 Z1006 20),Z6468,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1826,Z7555,Z1826,Z1826⟩,(R u119 (R u113 Z2720 113) 119),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5265 u60 60) u124 124),Z141,Z141⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z6810 u104 104),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2152,(R Z7810 u104 104),Z2152,Z2152⟩,(R Z2994 u124 124)⟩,⟨⟨(R u8 Z369 8),Z5978,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u20 Z1415 20),(R Z7011 u104 104),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2319 109),Z3430⟩,⟨⟨(R u80 Z755 80),Z6246,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1592 93),(R Z7345 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2522,Z3741⟩,⟨⟨Z1114,Z6516,Z1114,Z1114⟩,⟨Z1852,(R Z7597 u104 104),Z1852,Z1852⟩,Z2771,(R (R Z4968 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1143,Z6630,Z1143,Z1143⟩,⟨Z1937,Z7658,Z1937,Z1937⟩,(R u119 Z2822 119)⟩,⟨⟨Z244,(R (R Z5584 u60 60) u124 124),Z244,Z244⟩,⟨Z1342,Z6841,Z1342,Z1342⟩,Z2198,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z502,Z6032,Z502,Z502⟩,⟨(R u93 Z1490 93),Z7093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2357 109),Z3533⟩,⟨⟨(R Z934 u81 81),Z6392,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1750,(R Z7504 u104 104),Z1750,Z1750⟩,(R u49 Z2577 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5046 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u119 Z1184 119),Z6732,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1976 u104 104),Z7712,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u64 Z2858 64)⟩,⟨⟨(R Z295 u72 72),(R (R Z5751 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1368,Z6869,Z1368,Z1368⟩,Z2238,(R u64 Z3267 64)⟩,⟨⟨Z551,Z6108,Z551,Z551⟩,⟨(R u29 Z1508 29),(R Z7137 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3632⟩,⟨⟨(R u20 Z994 20),Z6440,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7533,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2628,(R (R Z4917 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1216,Z6794,Z1216,Z1216⟩,⟨(R u45 Z2084 45),(R Z7769 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2946⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5863 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,Z6948,Z1401,Z1401⟩,(R (R Z2292 u76 76) u124 124),Z3337⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6164,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z7308,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2492 49),Z3680⟩,⟨⟨Z1042,Z6476,Z1042,Z1042⟩,⟨Z1830,(R Z7570 u104 104),Z1830,Z1830⟩,Z2750,(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5310 u60 60) u124 124),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),Z6815,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2175,Z2999⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5986,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),Z7054,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u109 Z2323 109),Z3455⟩,⟨⟨(R u80 Z806 80),Z6350,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,(R Z7362 u104 104),Z1606,Z1606⟩,(R u49 Z2527 49),Z3763⟩,⟨⟨Z1121,(R Z6540 u104 104),Z1121,Z1121⟩,⟨Z1859,Z7618,Z1859,Z1859⟩,Z2775,(R (R Z4977 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,Z6664,Z1147,Z1147⟩,⟨Z1948,Z7671,Z1948,Z1948⟩,(R u119 (R Z2836 u103 103) 119)⟩,⟨⟨(R u8 Z262 8),(R (R Z5650 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1347,Z6846,Z1347,Z1347⟩,Z2217,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z507 u76 76),Z6054,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1494 93),Z7107,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2361 109),Z3543⟩,⟨⟨Z979,Z6408,Z979,Z979⟩,⟨(R Z1760 u97 97),Z7509,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2590 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5050 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u119 Z1193 119),Z6737,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R u39 Z2002 39) u55 55),(R Z7733 u104 104),(R (R u39 Z2002 39) u55 55),(R (R u39 Z2002 39) u55 55)⟩,(R u119 Z2870 119)⟩,⟨⟨(R Z299 u72 72),(R (R Z5771 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1380,Z6885,Z1380,Z1380⟩,Z2242,(R u64 Z3274 64)⟩,⟨⟨Z557,Z6122,Z557,Z557⟩,⟨(R u93 Z1528 93),(R Z7146 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2411 109),Z3639⟩,⟨⟨(R u20 Z998 20),Z6454,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1818,(R Z7539 u104 104),Z1818,Z1818⟩,(R (R Z2676 u84 84) u124 124),(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5224,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1221 8),(R Z6798 u104 104),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2121 109),(R Z7774 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u8 Z354 8),(R (R Z5870 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1406,Z6973,Z1406,Z1406⟩,(R u45 Z2303 45),Z3393⟩,⟨⟨(R u80 Z708 80),Z6186,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1568 29),Z7314,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3719⟩,⟨⟨(R u93 Z1077 93),Z6494,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z7575,Z1834,Z1834⟩,Z2758,(R (R Z4959 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5461 u60 60) u124 124),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1299 93),(R Z6821 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2182,Z3037⟩,⟨⟨(R u65 Z440 65),(R Z5998 u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z7060 u104 104),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,(R u109 Z2328 109),Z3462⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6358,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u80 Z1640 80),Z7390,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u113 Z2549 113),Z3797⟩,⟨⟨Z1127,Z6578,Z1127,Z1127⟩,⟨(R Z1866 u104 104),Z7633,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2779,(R (R Z4989 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5027 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u55 55),Z6684,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1967,Z7691,Z1967,Z1967⟩,Z2840⟩,⟨⟨Z281,(R (R Z5705 u60 60) u124 124),Z281,Z281⟩,⟨Z1354,Z6851,Z1354,Z1354⟩,Z2222,(R Z3205 u128 128)⟩,⟨⟨Z512,Z6062,Z512,Z512⟩,⟨(R u93 Z1498 93),Z7119,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2365 109),Z3591⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6416,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1765,Z7515,Z1765,Z1765⟩,(R u113 Z2604 113),(R (R Z4906 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z6742,Z1203,Z1203⟩,⟨(R u39 (R u8 Z2037 8) 39),Z7738,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5799 u60 60) u124 124),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1390,Z6890,Z1390,Z1390⟩,(R (R Z2266 u12 12) u60 60),(R u64 Z3284 64)⟩,⟨⟨(R Z561 u76 76),Z6132,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1533 93),Z7203,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2424 109),Z3647⟩,⟨⟨(R u20 Z1002 20),(R Z6462 u104 104),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1822,(R Z7544 u104 104),Z1822,Z1822⟩,(R (R Z2680 u84 84) u124 124),(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5234,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,Z6803,Z1242,Z1242⟩,⟨Z2136,(R Z7797 u104 104),Z2136,Z2136⟩,Z2990⟩,⟨⟨(R u8 Z360 8),Z5960,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,(R Z6984 u104 104),Z1410,Z1410⟩,(R u109 Z2315 109),Z3413⟩,⟨⟨Z722,(R Z6204 u104 104),Z722,Z722⟩,⟨(R u93 Z1582 93),Z7334,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2511 113),Z3730⟩,⟨⟨Z1095,Z6506,Z1095,Z1095⟩,⟨Z1838,Z7582,Z1838,Z1838⟩,Z2764,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5506 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1322,(R Z6831 u104 104),Z1322,Z1322⟩,Z2186,Z3044⟩,⟨⟨(R u65 Z452 65),Z6006,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),Z7083,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2333 45),Z3467⟩,⟨⟨(R u20 Z894 20),(R Z6369 u104 104),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u80 Z1649 80),(R Z7493 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u113 Z2553 113),Z3823⟩,⟨⟨Z1133,(R Z6602 u104 104),Z1133,Z1133⟩,⟨(R Z1870 u104 104),Z7638,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2783,(R (R Z4998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5005 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1138,(R Z6612 u104 104),Z1138,Z1138⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7652 u104 104),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u119 Z2817 119)⟩,⟨⟨(R u65 Z232 65),Z5538,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,Z6837,Z1336,Z1336⟩,Z2193,(R Z3050 u124 124)⟩,⟨⟨(R Z483 u12 12),Z6020,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1487 93),Z7088,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2338 45),Z3527⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6378,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1735 u33 33),Z7501,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2558 113),Z3850⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5040 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1180,Z6720,Z1180,Z1180⟩,⟨(R Z1973 u104 104),(R Z7706 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u64 Z2855 64)⟩,⟨⟨Z292,Z5742,Z292,Z292⟩,⟨Z1359,(R Z6860 u104 104),Z1359,Z1359⟩,Z2235,Z3211⟩,⟨⟨(R Z536 u12 12),Z6080,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z7126,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3616⟩,⟨⟨(R u20 Z991 20),Z6428,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1801,Z7526,Z1801,Z1801⟩,(R u113 Z2615 113),(R (R Z4912 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5112 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1211 8),Z6772,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2045 8),Z7748,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u113 Z2934 113)⟩,⟨⟨Z343,(R (R Z5814 u60 60) u124 124),Z343,Z343⟩,⟨Z1395,Z6898,Z1395,Z1395⟩,Z2273,Z3326⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6148,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z7242,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u80 Z2474 80),Z3675⟩,⟨⟨(R u20 Z1007 20),Z6470,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1827,Z7559,Z1827,Z1827⟩,Z2734,(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z147 8) 20),(R (R Z5282 u60 60) u124 124),(R u20 (R u8 Z147 8) 20),(R u20 (R u8 Z147 8) 20)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6811,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2156,Z7825,Z2156,Z2156⟩,(R Z2995 u124 124)⟩,⟨⟨(R u8 Z372 8),Z5980,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u20 Z1418 20),Z7029,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2320 109),Z3451⟩,⟨⟨(R u80 Z756 80),Z6250,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1593 93),Z7346,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2523 49),Z3756⟩,⟨⟨Z1116,Z6524,Z1116,Z1116⟩,⟨Z1853,Z7599,Z1853,Z1853⟩,Z2772,(R (R Z4970 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5010 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,Z6636,Z1144,Z1144⟩,⟨Z1940,(R Z7661 u104 104),Z1940,Z1940⟩,(R u119 Z2828 119)⟩,⟨⟨Z247,(R (R Z5605 u60 60) u124 124),Z247,Z247⟩,⟨Z1344,Z6842,Z1344,Z1344⟩,Z2199,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z503,Z6046,Z503,Z503⟩,⟨(R u93 Z1491 93),Z7095,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2358 109),Z3536⟩,⟨⟨Z936,Z6402,Z936,Z936⟩,⟨Z1751,Z7505,Z1751,Z1751⟩,(R u49 Z2578 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5047 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,Z6734,Z1186,Z1186⟩,⟨(R u39 Z1984 39),Z7716,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2859⟩,⟨⟨(R Z296 u72 72),Z5757,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1370,Z6871,Z1370,Z1370⟩,Z2239,(R u64 Z3268 64)⟩,⟨⟨Z554,Z6114,Z554,Z554⟩,⟨(R u29 Z1509 29),Z7138,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3633⟩,⟨⟨(R u20 Z995 20),Z6444,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7534,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R Z2649 u60 60),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5162 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1217 8),Z6795,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2110 109),(R Z7770 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2952⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5866 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,Z6950,Z1402,Z1402⟩,(R (R Z2294 u76 76) u124 124),Z3339⟩,⟨⟨Z671,Z6180,Z671,Z671⟩,⟨(R u29 Z1564 29),Z7309,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2495 49),Z3684⟩,⟨⟨(R u29 Z1044 29),Z6484,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z7571,Z1831,Z1831⟩,Z2754,(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5311 u60 60) u124 124),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),Z6818,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2176,Z3018⟩,⟨⟨Z406,Z5988,Z406,Z406⟩,⟨(R (R Z1462 u76 76) u124 124),Z7055,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u109 Z2324 109),Z3456⟩,⟨⟨(R u80 Z807 80),Z6352,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1627 u16 16),(R Z7370 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2528 49),Z3767⟩,⟨⟨Z1122,Z6548,Z1122,Z1122⟩,⟨Z1860,Z7620,Z1860,Z1860⟩,Z2776,(R (R Z4978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5023 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1148,Z6668,Z1148,Z1148⟩,⟨Z1956,Z7680,Z1956,Z1956⟩,(R u119 (R Z2837 u103 103) 119)⟩,⟨⟨(R u8 Z263 8),(R (R Z5651 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1348,(R Z6848 u104 104),Z1348,Z1348⟩,Z2218,(R u64 Z3169 64)⟩,⟨⟨(R Z508 u76 76),Z6056,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1495 93),(R Z7110 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2362 109),Z3564⟩,⟨⟨Z980,Z6410,Z980,Z980⟩,⟨(R Z1761 u97 97),Z7510,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2591 49),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,Z6738,Z1195,Z1195⟩,⟨(R u39 Z2032 39),Z7734,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u119 Z2873 119)⟩,⟨⟨Z300,(R (R Z5783 u60 60) u124 124),Z300,Z300⟩,⟨Z1383,Z6887,Z1383,Z1383⟩,Z2243,(R u64 Z3278 64)⟩,⟨⟨Z558,Z6124,Z558,Z558⟩,⟨(R u93 Z1530 93),(R Z7147 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2412 109),Z3642⟩,⟨⟨(R u20 Z999 20),Z6456,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1819,(R Z7540 u104 104),Z1819,Z1819⟩,(R Z2677 u84 84),(R (R Z4923 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5231,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1229,Z6799,Z1229,Z1229⟩,⟨(R u109 Z2122 109),Z7776,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2978⟩,⟨⟨(R u8 Z356 8),(R (R Z5872 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1407,(R Z6974 u104 104),Z1407,Z1407⟩,(R u45 Z2312 45),Z3395⟩,⟨⟨(R u80 Z709 80),Z6188,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1569 29),Z7321,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2506 113),Z3725⟩,⟨⟨(R u93 Z1082 93),Z6498,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z7579,Z1835,Z1835⟩,Z2760,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5474,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1304 u81 81),Z6823,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2183,Z3038⟩,⟨⟨(R u65 Z441 65),(R Z6000 u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z7061,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2330 45),Z3463⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z6360,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1643,Z7489,Z1643,Z1643⟩,(R u113 Z2550 113),Z3799⟩,⟨⟨Z1128,Z6580,Z1128,Z1128⟩,⟨(R Z1867 u104 104),Z7634,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2780,(R (R Z4991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5028 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,Z6713,Z1175,Z1175⟩,⟨Z1968,(R Z7697 u104 104),Z1968,Z1968⟩,(R u64 Z2851 64)⟩,⟨⟨Z282,(R (R Z5722 u60 60) u124 124),Z282,Z282⟩,⟨Z1355,Z6853,Z1355,Z1355⟩,Z2223,(R Z3206 u128 128)⟩,⟨⟨Z528,Z6068,Z528,Z528⟩,⟨(R u93 Z1499 93),(R Z7120 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2383 45),Z3596⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R Z6420 u104 104),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u39 Z1770 39),Z7516,(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2605 113),(R (R Z4907 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),Z6743,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z2038 39),(R Z7741 u104 104),(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z314,Z5800,Z314,Z314⟩,⟨Z1391,Z6891,Z1391,Z1391⟩,(R (R Z2267 u12 12) u60 60),(R u64 (R Z3289 u60 60) 64)⟩,⟨⟨(R Z562 u76 76),Z6136,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1534 93),Z7204,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2435,Z3649⟩,⟨⟨(R u20 Z1003 20),(R Z6464 u104 104),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1823,Z7546,Z1823,Z1823⟩,(R u119 (R u113 Z2708 113) 119),(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5244 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6806,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2138,(R Z7798 u104 104),Z2138,Z2138⟩,Z2991⟩,⟨⟨(R u8 Z363 8),Z5964,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1411,Z6985,Z1411,Z1411⟩,(R u109 Z2316 109),Z3417⟩,⟨⟨Z724,Z6224,Z724,Z724⟩,⟨(R u93 Z1583 93),Z7336,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2512 113),Z3732⟩,⟨⟨Z1107,Z6510,Z1107,Z1107⟩,⟨Z1846,Z7583,Z1846,Z1846⟩,Z2768,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5507 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1323,Z6832,Z1323,Z1323⟩,Z2187,(R Z3046 u124 124)⟩,⟨⟨Z455,Z6008,Z455,Z455⟩,⟨(R u29 Z1483 29),Z7084,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2334 45),Z3498⟩,⟨⟨Z926,(R Z6370 u104 104),Z926,Z926⟩,⟨(R Z1654 u128 128),Z7494,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u113 Z2554 113),Z3830⟩,⟨⟨Z1134,(R Z6604 u104 104),Z1134,Z1134⟩,⟨Z1871,Z7641,Z1871,Z1871⟩,Z2784,(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5007 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1140,(R Z6620 u104 104),Z1140,Z1140⟩,⟨Z1924,Z7653,Z1924,Z1924⟩,(R u119 Z2818 119)⟩,⟨⟨(R u65 Z233 65),(R (R Z5539 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1337,Z6839,Z1337,Z1337⟩,Z2196,Z3051⟩,⟨⟨Z491,Z6024,Z491,Z491⟩,⟨(R u93 Z1488 93),Z7089,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2339 45),Z3528⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6380,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1736 u33 33),Z7502,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2574,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5041 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u119 Z1181 119),(R Z6723 u104 104),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1974 u104 104),(R Z7709 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2856⟩,⟨⟨Z293,(R (R Z5747 u60 60) u124 124),Z293,Z293⟩,⟨Z1360,Z6863,Z1360,Z1360⟩,Z2236,(R Z3260 u128 128)⟩,⟨⟨(R Z537 u12 12),Z6082,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1506 29),Z7128,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2394 45),Z3617⟩,⟨⟨(R u20 Z992 20),Z6430,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1811,(R Z7531 u104 104),Z1811,Z1811⟩,(R u113 Z2616 113),(R (R Z4914 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5135 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 (R u8 Z1213 8) 20),Z6773,(R u20 (R u8 Z1213 8) 20),(R u20 (R u8 Z1213 8) 20)⟩,⟨(R u8 Z2046 8),Z7749,(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z347 u72 72),Z5839,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1396,Z6906,Z1396,Z1396⟩,Z2279,Z3333⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6150,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z7285,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2482 u104 104) u128 128),Z3677⟩,⟨⟨(R u20 Z1008 20),Z6472,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z7567,Z1828,Z1828⟩,Z2748,(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z153 8) 20),(R (R Z5295 u60 60) u124 124),(R u20 (R u8 Z153 8) 20),(R u20 (R u8 Z153 8) 20)⟩,⟨(R u29 Z1255 29),Z6812,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z7835,Z2159,Z2159⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z5982,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u20 Z1424 20),Z7039,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2321 109),Z3452⟩,⟨⟨(R u80 Z759 80),(R Z6264 u104 104),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1594 93),Z7347,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨Z1118,Z6536,Z1118,Z1118⟩,⟨Z1854,(R Z7606 u104 104),Z1854,Z1854⟩,Z2773,(R (R Z4975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5011 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1145,Z6654,Z1145,Z1145⟩,⟨Z1943,Z7668,Z1943,Z1943⟩,(R u119 Z2831 119)⟩,⟨⟨Z256,(R (R Z5635 u60 60) u124 124),Z256,Z256⟩,⟨Z1345,Z6843,Z1345,Z1345⟩,Z2209,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z504,Z6050,Z504,Z504⟩,⟨(R u93 Z1492 93),Z7096,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2359 109),Z3540⟩,⟨⟨(R u20 Z941 20),Z6404,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1755,Z7506,Z1755,Z1755⟩,(R u49 Z2579 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 Z1187 119),Z6735,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u39 Z1999 39),Z7718,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u64 Z2860 64)⟩,⟨⟨(R Z297 u72 72),Z5759,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1374,Z6872,Z1374,Z1374⟩,Z2240,(R u64 Z3272 64)⟩,⟨⟨Z555,Z6116,Z555,Z555⟩,⟨(R u29 Z1510 29),Z7143,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2398 45),Z3635⟩,⟨⟨(R u20 Z996 20),Z6450,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1815 u97 97),Z7536,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2660,(R (R Z4919 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5187 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 (R u8 Z1218 8) 20),Z6796,(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u109 Z2115 109),(R Z7771 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2965⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5867 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,(R Z6951 u104 104),Z1403,Z1403⟩,(R u45 Z2297 45),Z3375⟩,⟨⟨(R Z694 u16 16),Z6182,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z7311,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2496 49),Z3688⟩,⟨⟨(R u93 Z1070 93),Z6486,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,Z7572,Z1832,Z1832⟩,Z2755,(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5420,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),Z6819,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2177,(R Z3021 u60 60)⟩,⟨⟨(R u1 Z408 1),Z5992,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z7057,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,(R u109 Z2325 109),Z3458⟩,⟨⟨(R u80 Z813 80),Z6354,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1637,(R Z7375 u104 104),Z1637,Z1637⟩,(R u49 Z2530 49),Z3793⟩,⟨⟨Z1124,Z6552,Z1124,Z1124⟩,⟨Z1864,Z7621,Z1864,Z1864⟩,Z2777,(R (R Z4979 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5025 u12 12) u76 76),Z35,Z35⟩,⟨Z1154,Z6680,Z1154,Z1154⟩,⟨Z1957,Z7688,Z1957,Z1957⟩,(R u119 (R Z2838 u103 103) 119)⟩,⟨⟨Z267,(R (R Z5660 u60 60) u124 124),Z267,Z267⟩,⟨Z1349,Z6849,Z1349,Z1349⟩,Z2219,Z3183⟩,⟨⟨(R Z509 u76 76),Z6058,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),Z7112,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2363 109),Z3566⟩,⟨⟨Z982,Z6412,Z982,Z982⟩,⟨(R Z1762 u97 97),Z7513,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u119 (R u113 Z2602 113) 119),Z3889⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5052 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1201,Z6739,Z1201,Z1201⟩,⟨(R u39 Z2033 39),Z7735,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2879⟩,⟨⟨(R u8 Z308 8),(R (R Z5786 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1388,Z6888,Z1388,Z1388⟩,Z2247,(R u64 Z3279 64)⟩,⟨⟨(R Z559 u76 76),Z6126,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z7156,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2420 109),Z3644⟩,⟨⟨(R u20 Z1000 20),Z6458,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1820,(R Z7541 u104 104),Z1820,Z1820⟩,(R (R Z2678 u84 84) u124 124),(R (R Z4924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5232 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1231,Z6800,Z1231,Z1231⟩,⟨(R u109 Z2128 109),Z7782,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2979⟩,⟨⟨(R u8 Z357 8),Z5954,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1408,Z6977,Z1408,Z1408⟩,(R u109 Z2313 109),Z3397⟩,⟨⟨(R u80 Z711 80),Z6190,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1580 93),Z7326,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2507 113),Z3726⟩,⟨⟨(R u93 Z1083 93),(R Z6502 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z7580 u104 104),Z1836,Z1836⟩,Z2762,(R (R Z4962 u12 12) u76 76)⟩⟩,⟨⟨⟨Z194,(R (R Z5478 u60 60) u124 124),Z194,Z194⟩,⟨Z1307,Z6829,Z1307,Z1307⟩,Z2184,Z3042⟩,⟨⟨(R u65 Z446 65),Z6002,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),Z7066,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2331 45),Z3464⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6366,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u80 Z1644 80),Z7490,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2551 113),Z3811⟩,⟨⟨Z1131,Z6582,Z1131,Z1131⟩,⟨Z1868,(R Z7635 u104 104),Z1868,Z1868⟩,Z2781,(R (R Z4995 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5036 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,Z6717,Z1177,Z1177⟩,⟨Z1969,Z7698,Z1969,Z1969⟩,Z2852⟩,⟨⟨Z283,Z5734,Z283,Z283⟩,⟨Z1356,(R Z6856 u104 104),Z1356,Z1356⟩,Z2224,(R Z3207 u128 128)⟩,⟨⟨Z531,(R Z6070 u104 104),Z531,Z531⟩,⟨(R u29 Z1501 29),Z7121,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3613⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6422,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z7522,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u119 (R u113 Z2612 113) 119),(R (R Z4908 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5056 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1205,Z6753,Z1205,Z1205⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z7742 u104 104),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u39 Z315 39),(R (R Z5808 u60 60) u124 124),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1392,(R Z6893 u104 104),Z1392,Z1392⟩,(R (R Z2268 u12 12) u60 60),Z3317⟩,⟨⟨(R Z563 u76 76),(R Z6138 u104 104),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1535 93),Z7206,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u64 Z2452 64),Z3651⟩,⟨⟨(R u20 Z1004 20),Z6466,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1824,Z7552,Z1824,Z1824⟩,(R u113 Z2713 113),(R (R Z4930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5252,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6807,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2150,(R Z7801 u104 104),Z2150,Z2150⟩,Z2992⟩,⟨⟨(R u8 Z365 8),Z5974,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1412,Z6990,Z1412,Z1412⟩,(R u109 Z2317 109),Z3422⟩,⟨⟨(R Z747 u16 16),Z6238,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z7341,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2515 113),Z3733⟩,⟨⟨Z1108,Z6512,Z1108,Z1108⟩,⟨Z1847,Z7591,Z1847,Z1847⟩,Z2769,(R (R Z4966 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5526,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z6833,Z1327,Z1327⟩,Z2188,(R Z3047 u124 124)⟩,⟨⟨Z459,Z6010,Z459,Z459⟩,⟨(R u93 Z1484 93),Z7085,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2335 45),Z3500⟩,⟨⟨Z927,(R Z6371 u104 104),Z927,Z927⟩,⟨Z1712,Z7495,Z1712,Z1712⟩,(R u113 Z2555 113),Z3843⟩,⟨⟨Z1135,(R Z6606 u104 104),Z1135,Z1135⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7643,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2785,(R (R Z5000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5008 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,(R Z6624 u104 104),Z1142,Z1142⟩,⟨Z1936,Z7654,Z1936,Z1936⟩,(R u119 Z2820 119)⟩,⟨⟨(R u65 Z239 65),(R (R Z5581 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1341,(R Z6840 u104 104),Z1341,Z1341⟩,Z2197,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z495,Z6030,Z495,Z495⟩,⟨(R u93 Z1489 93),Z7092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2356 109),Z3531⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6382,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1749,Z7503,Z1749,Z1749⟩,Z2575,Z3856⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u119 Z1183 119),Z6725,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z1975,(R Z7710 u104 104),Z1975,Z1975⟩,(R u64 Z2857 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z5750 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1362,Z6864,Z1362,Z1362⟩,Z2237,(R u64 Z3266 64)⟩,⟨⟨Z550,Z6084,Z550,Z550⟩,⟨(R u29 Z1507 29),(R Z7129 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2395 45),Z3620⟩,⟨⟨(R u20 Z993 20),Z6432,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7532,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2617 113),(R (R Z4915 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5145 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1215 8),Z6793,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2050 8),Z7754,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2942⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5847 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1400,Z6947,Z1400,Z1400⟩,(R (R Z2291 u76 76) u124 124),Z3335⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6152,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z7307,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2491 49),Z3679⟩,⟨⟨(R u20 Z1009 20),Z6474,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1829,Z7568,Z1829,Z1829⟩,Z2749,(R (R Z4952 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),(R (R Z5307 u60 60) u124 124),(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨(R u93 Z1281 93),Z6813,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,Z7846,Z2164,Z2164⟩,(R Z2998 u124 124)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5984,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1440,Z7042,Z1440,Z1440⟩,(R u109 Z2322 109),Z3454⟩,⟨⟨Z776,Z6272,Z776,Z776⟩,⟨(R u93 Z1595 93),Z7351,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2525 49),Z3759⟩,⟨⟨Z1119,(R Z6538 u104 104),Z1119,Z1119⟩,⟨Z1858,Z7612,Z1858,Z1858⟩,Z2774,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5015 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z6656,Z1146,Z1146⟩,⟨Z1946,Z7670,Z1946,Z1946⟩,(R u119 (R Z2834 u103 103) 119)⟩,⟨⟨(R u8 Z261 8),(R (R Z5647 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1346,Z6845,Z1346,Z1346⟩,Z2212,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z506 u76 76),Z6052,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),Z7101,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2360 109),Z3542⟩,⟨⟨(R Z962 u17 17),Z6406,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1759 u97 97),Z7507,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2589 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5049 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u119 Z1190 119),Z6736,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R (R u39 Z2001 39) u55 55),Z7725,(R (R u39 Z2001 39) u55 55),(R (R u39 Z2001 39) u55 55)⟩,(R u119 Z2867 119)⟩,⟨⟨Z298,Z5768,Z298,Z298⟩,⟨Z1377,Z6876,Z1377,Z1377⟩,Z2241,(R u64 Z3273 64)⟩,⟨⟨Z556,Z6120,Z556,Z556⟩,⟨(R u93 Z1527 93),(R Z7145 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2409 109),Z3637⟩,⟨⟨(R u20 Z997 20),Z6452,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7537,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2666,(R (R Z4920 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5219 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 (R u8 Z1220 8) 20),Z6797,(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u109 Z2116 109),(R Z7773 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z352 u103 103),(R (R Z5869 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,Z6971,Z1404,Z1404⟩,(R u45 Z2299 45),Z3392⟩,⟨⟨(R Z695 u16 16),Z6184,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1567 29),(R Z7312 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2499 49),Z3715⟩,⟨⟨(R u93 Z1076 93),Z6488,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,Z7573,Z1833,Z1833⟩,Z2757,(R (R Z4957 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5459,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1293 93),Z6820,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2178,(R Z3023 u60 60)⟩,⟨⟨(R u65 Z434 65),Z5996,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z7059,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,(R u109 Z2326 109),Z3460⟩,⟨⟨(R u80 Z819 80),Z6356,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1638 80),Z7381,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2532 49),Z3794⟩,⟨⟨Z1125,(R Z6572 u104 104),Z1125,Z1125⟩,⟨(R Z1865 u104 104),Z7625,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2778,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1169,Z6682,Z1169,Z1169⟩,⟨Z1960,(R Z7689 u104 104),Z1960,Z1960⟩,(R u119 (R Z2839 u103 103) 119)⟩,⟨⟨Z272,(R (R Z5702 u60 60) u124 124),Z272,Z272⟩,⟨Z1353,Z6850,Z1353,Z1353⟩,Z2220,Z3202⟩,⟨⟨(R Z511 u76 76),Z6060,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1497 93),Z7118,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2364 109),Z3575⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6414,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),(R Z7514 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2603 113),(R (R Z4904 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5053 u12 12) u76 76),Z88,Z88⟩,⟨(R u20 Z1202 20),(R Z6740 u104 104),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z7736,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R (R Z2892 u104 104) u128 128)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5787 u60 60) u124 124),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1389,Z6889,Z1389,Z1389⟩,(R Z2263 u60 60),(R u64 Z3280 64)⟩,⟨⟨(R Z560 u76 76),Z6128,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1532 93),Z7165,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u109 Z2421 109),Z3645⟩,⟨⟨(R u20 Z1001 20),Z6460,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1821,(R Z7543 u104 104),Z1821,Z1821⟩,(R (R Z2679 u84 84) u124 124),(R (R Z4925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5233,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1236,Z6801,Z1236,Z1236⟩,⟨(R Z2133 u97 97),Z7789,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2989⟩,⟨⟨(R u8 Z359 8),Z5956,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1409,Z6982,Z1409,Z1409⟩,(R u109 Z2314 109),Z3399⟩,⟨⟨(R u80 Z712 80),Z6192,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),Z7332,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2508 113),Z3729⟩,⟨⟨(R Z1091 u81 81),(R Z6504 u104 104),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1837,Z7581,Z1837,Z1837⟩,Z2763,(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5503 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1321,Z6830,Z1321,Z1321⟩,Z2185,Z3043⟩,⟨⟨(R u65 Z447 65),Z6004,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1472 29),Z7082,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2332 45),Z3465⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6368,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1646 80),Z7492,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u113 Z2552 113),Z3813⟩,⟨⟨Z1132,Z6584,Z1132,Z1132⟩,⟨(R Z1869 u104 104),Z7637,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2782,(R (R Z4996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5037 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u119 Z1178 119),Z6718,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1971 u104 104),Z7699,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2853⟩,⟨⟨Z290,(R (R Z5735 u60 60) u124 124),Z290,Z290⟩,⟨Z1357,(R Z6857 u104 104),Z1357,Z1357⟩,Z2225,(R Z3208 u128 128)⟩,⟨⟨(R Z533 u12 12),(R Z6072 u104 104),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1502 29),Z7122,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2385 45),Z3614⟩,⟨⟨(R Z988 u81 81),Z6424,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1799,(R Z7523 u104 104),Z1799,Z1799⟩,(R u119 (R u113 Z2613 113) 119),(R (R Z4909 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5070 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 (R u8 Z1207 8) 20),Z6768,(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z7743 u104 104),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u39 Z320 39),(R (R Z5811 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1393,Z6895,Z1393,Z1393⟩,Z2269,Z3319⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6140 u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R Z7207 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2457 u16 16),Z3671⟩,⟨⟨(R u20 Z1005 20),Z6467,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1825,Z7554,Z1825,Z1825⟩,(R u119 (R u113 Z2719 113) 119),(R (R Z4933 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z5255 u60 60) u124 124),Z139,Z139⟩,⟨(R Z1251 u72 72),Z6809,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2151,(R Z7803 u104 104),Z2151,Z2151⟩,(R Z2993 u124 124)⟩,⟨⟨(R u8 Z366 8),Z5976,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1414,(R Z7009 u104 104),Z1414,Z1414⟩,(R u109 Z2318 109),Z3427⟩,⟨⟨(R Z748 u16 16),Z6242,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z7344,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3738⟩,⟨⟨Z1111,Z6514,Z1111,Z1111⟩,⟨Z1848,Z7592,Z1848,Z1848⟩,Z2770,(R (R Z4967 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5535,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z6834,Z1330,Z1330⟩,Z2189,(R Z3048 u124 124)⟩,⟨⟨Z478,Z6012,Z478,Z478⟩,⟨(R u93 Z1485 93),Z7086,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2336 45),Z3505⟩,⟨⟨Z928,(R Z6372 u104 104),Z928,Z928⟩,⟨(R Z1733 u33 33),Z7496,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2556 113),Z3847⟩,⟨⟨Z1136,(R Z6608 u104 104),Z1136,Z1136⟩,⟨(R u109 Z1905 109),(R Z7644 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2786,(R (R Z5002 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23641 ok23641)
