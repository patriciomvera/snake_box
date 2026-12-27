import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s19301 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9150395800859894513704) (lf 1106053) (lf 1106053)) (node (lf 17114325175) (lf 8855401035659521736776) (lf 17114325175) (lf 17114325175)) (lf 130307900154029) (lf 10940022812)) (node (node (lf 1279055281468424204) (lf 8264961094718503436332) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 13758980235) (lf 9372081019704308629600) (lf 13758980235) (lf 13758980235)) (lf 136905641320661) (lf 1080980466318344259)) (node (node (lf 59926403915789) (lf 8855337970971087274030) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827019) (lf 15570108430) (lf 1827019) (lf 1827019)) (lf 9445872513900345131228) (lf 116558702215196)) (node (node (lf 4362526761) (lf 9371864823832450269238) (lf 4362526761) (lf 4362526761)) (node (lf 16443613413) (lf 1062940781457539110) (lf 16443613413) (lf 16443613413)) (lf 3408193) (lf 7084369466302363254814))) (node (node (node (lf 1105927) (lf 9371810772940340330536) (lf 1105927) (lf 1105927)) (node (lf 1728707) (lf 9298167931624653324364) (lf 1728707) (lf 1728707)) (lf 69826572574767) (lf 864790095440904244)) (node (node (lf 1351843) (lf 7822320301741961707564) (lf 1351843) (lf 1351843)) (node (lf 62128917192777) (lf 16845946950) (lf 62128917192777) (lf 62128917192777)) (lf 2023543) (lf 9371657643955939688476)) (node (node (lf 131403384971431) (lf 9298122879135705120814) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738461) (lf 15973138542) (lf 14832738461) (lf 14832738461)) (lf 9408965512754617893054) (lf 9371909845535072895004)) (node (node (lf 417835) (lf 9150666024534118629430) (lf 417835) (lf 417835)) (node (lf 16577798375) (lf 9076897090125446414440) (lf 16577798375) (lf 16577798375)) (lf 3211601) (lf 9298059819944828796958))) (node (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412670172895966150788) (lf 138553498501216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856946281) (lf 12886237248)) (node (node (lf 8412526037914533249156) (lf 8855392013067104190508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9003002017000365523092) (lf 138004547862540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310192311) (lf 7895981168451274506268)) (node (node (lf 1080969475363537064) (lf 7527172400960118521908) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 17248821471) (lf 130853024677926) (lf 17248821471) (lf 17248821471)) (lf 9482770506747171700960) (lf 9150341752166807830558)) (node (node (lf 4362575925) (lf 123158187999296) (lf 4362575925) (lf 4362575925)) (lf 108807751488355205353373736) (lf 3178857) (lf 9150539910550412492830))) (node (node (node (lf 118208171532423) (lf 9372026945722454507560) (lf 118208171532423) (lf 118208171532423)) (node (lf 4899528773) (lf 9372026969911710318676) (lf 4899528773) (lf 4899528773)) (lf 1153054011731837160) (lf 13690830915)) (node (node (lf 7046766631) (lf 7084369475098456277038) (lf 7046766631) (lf 7046766631)) (node (lf 991319) (lf 140754334285892) (lf 991319) (lf 991319)) (lf 1153058410315284712) (lf 8264961085922410414108)) (node (node (lf 1098981675319574692) (lf 8855446060660679245876) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990819) (lf 129757942218856) (lf 1990819) (lf 1990819)) (lf 3408159) (lf 7084333437505344225310)) (node (node (lf 16980091037) (lf 9150666030031676768320) (lf 16980091037) (lf 16980091037)) (lf 1925227) (lf 3219847) (lf 6641602578033813061672)))) (node (node (node (node (lf 1204359) (lf 7896026211044618059816) (lf 1204359) (lf 1204359)) (node (lf 9371810785588483047582) (lf 9298239987019668127816) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 139104396091565) (lf 1134996726765027356)) (node (node (lf 999903581552459926) (lf 7379562415175108132908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928820162573) (lf 1269774) (lf 59928820162573) (lf 59928820162573)) (lf 134706483601589) (lf 1080981565829988419)) (node (node (lf 15906218155) (lf 9150503890549486485550) (lf 15906218155) (lf 15906218155)) (node (lf 1728667) (lf 1228948) (lf 1728667) (lf 1728667)) (lf 9335178535360133824700) (lf 136349911810076)) (node (node (lf 991287) (lf 131953610063926) (lf 991287) (lf 991287)) (node (lf 16443547813) (lf 129752305074256) (lf 16443547813) (lf 16443547813)) (lf 3547567) (lf 8855256897381701435422))) (node (node (node (lf 11208417415) (lf 7896107275837910876200) (lf 11208417415) (lf 11208417415)) (node (lf 97926681115941660810297348) (lf 123159530176596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140203907735787) (lf 963869287243235380)) (node (node (lf 1351717) (lf 112161729380396) (lf 1351717) (lf 1351717)) (node (lf 14430150867) (lf 15838961772) (lf 14430150867) (lf 14430150867)) (lf 136905775538391) (lf 7084306414808068325404)) (node (node (lf 1433773) (lf 9371954891426951331886) (lf 1433773) (lf 1433773)) (node (lf 8523620447) (lf 11006509092) (lf 8523620447) (lf 8523620447)) (lf 141304359002305) (lf 9371954881531346681884)) (node (node (lf 1548459) (lf 109964048269376) (lf 1548459) (lf 1548459)) (lf 16040911047) (lf 3391835) (lf 9298077834343338311710))) (node (node (node (lf 99516339626117) (lf 8855392010868080934952) (lf 99516339626117) (lf 99516339626117)) (node (lf 12027736542807803314182) (lf 139654083887216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1657386792662171752) (lf 963875879145463872)) (node (node (lf 88859811084653856798556166) (lf 9298122878036193493036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804116066455) (lf 10403102868) (lf 135804116066455) (lf 135804116066455)) (lf 2039929) (lf 9371720694350722990108)) (node (node (lf 16308936883) (lf 9298059832039456702516) (lf 16308936883) (lf 16308936883)) (node (lf 942181) (lf 108864805060676) (lf 942181) (lf 942181)) (lf 9482761497348356702400) (lf 6641602572536254922782)) (node (node (lf 4094074909) (lf 139650862661696) (lf 4094074909) (lf 4094074909)) (lf 136904835915945) (lf 3408241) (lf 9298122870339612098590))) (node (node (node (lf 963857191810515078) (lf 95669054717996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7047028807) (lf 8855446079352376918102) (lf 7047028807) (lf 7047028807)) (lf 16577880275) (lf 14362001475)) (node (node (lf 15637749927) (lf 9150404811357684154414) (lf 15637749927) (lf 15637749927)) (node (lf 991317) (lf 114700) (lf 991317) (lf 991317)) (lf 140754200461544) (lf 105563585773596)) (node (node (lf 1499191) (lf 9372080995515052818484) (lf 1499191) (lf 1499191)) (node (lf 7852597349) (lf 135255768875116) (lf 7852597349) (lf 7852597349)) (lf 3227941) (lf 7822203200455068467230)) (node (node (lf 4362592303) (lf 112163608428616) (lf 4362592303) (lf 4362592303)) (lf 16040943819) (lf 3473789) (lf 7895981175048344272936)))) (node (node (node (node (lf 7158066364012550996100) (lf 9297978760649094119464) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2105537) (lf 117661435084876) (lf 2105537) (lf 2105537)) (lf 139104127393965) (lf 864780749256523806)) (node (node (lf 1843359) (lf 7896071249239915102252) (lf 1843359) (lf 1843359)) (node (lf 130306960629957) (lf 1269910) (lf 130306960629957) (lf 130306960629957)) (lf 136905641205973) (lf 6198817663272125448220)) (node (node (lf 15906349229) (lf 131953073193006) (lf 15906349229) (lf 15906349229)) (node (lf 15101305045) (lf 13288767558) (lf 15101305045) (lf 15101305045)) (lf 14093884496544365527102) (lf 8265096193911231774748)) (node (node (lf 434217) (lf 7896161326730020814902) (lf 434217) (lf 434217)) (node (lf 7047274535) (lf 1153012775078117412) (lf 7047274535) (lf 7047274535)) (lf 3293509) (lf 7822284265248361283614))) (node (node (node (lf 111062084173963) (lf 112161460944936) (lf 111062084173963) (lf 111062084173963)) (node (lf 112713432342661) (lf 139652204838996) (lf 112713432342661) (lf 112713432342661)) (lf 140203773452463) (lf 1144013272338382900)) (node (node (lf 88255274414891845003001860) (lf 117659287601196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8929188018558074372242) (lf 16375832692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 140204444672183) (lf 9150341751067296202780)) (node (node (lf 1974447) (lf 7896026217641687826484) (lf 1974447) (lf 1974447)) (node (lf 8523603999) (lf 134151425392676) (lf 8523603999) (lf 8523603999)) (lf 141304358772929) (lf 6346436652957855711262)) (node (node (lf 1564843) (lf 9298059838636526469184) (lf 1564843) (lf 1564843)) (lf 15503777959) (lf 3375457) (lf 123155906297886))) (node (node (node (lf 810733704834072708) (lf 8855401018067335692328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 127007083520135) (lf 8265105231896812109908) (lf 127007083520135) (lf 127007083520135)) (lf 141303419363565) (lf 1144019869408149568)) (node (node (lf 100617059360903) (lf 9298167914032467279916) (lf 100617059360903) (lf 100617059360903)) (node (lf 1108003719927611542) (lf 1130531060959739942) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8121131113) (lf 8855220867485170778140)) (node (node (lf 7852171301) (lf 117659824472116) (lf 7852171301) (lf 7852171301)) (node (lf 1990885) (lf 13288210502) (lf 1990885) (lf 1990885)) (lf 3244301) (lf 7822194193255813709854)) (node (node (lf 8389107741) (lf 9150539929242110165056) (lf 8389107741) (lf 8389107741)) (lf 136905372803273) (lf 3228021) (lf 9298167906335885885470))) (node (node (node (lf 237595) (lf 7084360466799689891884) (lf 237595) (lf 237595)) (node (lf 7047094345) (lf 9298239994716249522262) (lf 7047094345) (lf 7047094345)) (lf 2007157) (lf 16107044931)) (node (node (lf 11745468587) (lf 7896071250339426730030) (lf 11745468587) (lf 11745468587)) (node (lf 778315) (lf 15570108428) (lf 778315) (lf 778315)) (lf 2089211) (lf 9150449837458353291292)) (node (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 17181818990) (lf 7315693637) (lf 7315693637)) (lf 3227943) (lf 9150368773764572102686)) (node (node (lf 8523341879) (lf 117661166649416) (lf 8523341879) (lf 8523341879)) (lf 68727060930637) (lf 3383707) (lf 9371720700947792756776)))) (node (node (node (node (lf 4630814725) (lf 7896071247040891846696) (lf 4630814725) (lf 4630814725)) (node (lf 680003) (lf 138552156323916) (lf 680003) (lf 680003)) (lf 9298240007368015970476) (lf 1116985077504344104)) (node (node (lf 1843393) (lf 9298023798844391161900) (lf 1843393) (lf 1843393)) (node (lf 129757137707210) (lf 16845684774) (lf 129757137707210) (lf 129757137707210)) (lf 139104664461493) (lf 86871887822876)) (node (node (lf 61026049777679) (lf 7896161322331974303790) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804045) (lf 16509993078) (lf 14832804045) (lf 14832804045)) (lf 9445881521099734106334) (lf 8265105201110486532124)) (node (node (lf 991273) (lf 9298122883533751631926) (lf 991273) (lf 991273)) (node (lf 7986798663) (lf 1153051258119880742) (lf 7986798663) (lf 7986798663)) (lf 3260743) (lf 9371810767442782191646))) (node (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 8412670172896167502018) (lf 138552827412566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144046262788374702) (lf 12214362166)) (node (node (lf 125906229502117) (lf 138550008840236) (lf 125906229502117) (lf 125906229502117)) (node (lf 1098999269653364932) (lf 2097307) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719) (lf 6641602571436743295004)) (node (node (lf 1974445) (lf 105565196386356) (lf 1974445) (lf 1974445)) (node (lf 14967038111) (lf 108862791794726) (lf 14967038111) (lf 14967038111)) (lf 141304224686305) (lf 7084306415907579953182)) (node (node (lf 1466523) (lf 8265060184905422045248) (lf 1466523) (lf 1466523)) (lf 108807751488355205487820872) (lf 3514795) (lf 139648580960286))) (node (node (node (lf 100615985488019) (lf 8855446054063609479208) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466154191170060422) (lf 9371909876321398472788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141303419347177) (lf 954873077803057219)) (node (node (lf 8486322021408760414342) (lf 9372080991117006307372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 712789) (lf 1130533261996294212) (lf 712789) (lf 712789)) (lf 136905775554793) (lf 9297969746852769595420)) (node (node (lf 134702859460773) (lf 138550545711156) (lf 134702859460773) (lf 134702859460773)) (node (lf 1892515) (lf 17181491270) (lf 1892515) (lf 1892515)) (lf 3473693) (lf 9150359766565317345310)) (node (node (lf 12685058205) (lf 9150548936441364922432) (lf 12685058205) (lf 12685058205)) (lf 9150666052579048063144) (lf 3252619) (lf 9372026940224896368670))) (node (node (node (lf 1269907) (lf 9150395803058917769260) (lf 1269907) (lf 1269907)) (node (lf 127556839325892) (lf 9150666047623862812768) (lf 127556839325892) (lf 127556839325892)) (lf 112434676557187077582258228) (lf 16912449603)) (node (node (lf 15772016811) (lf 9298023799943902789678) (lf 15772016811) (lf 15772016811)) (node (lf 1810635) (lf 11140382734) (lf 1810635) (lf 1810635)) (lf 14020088513050675347516) (lf 9298059818845317169180)) (node (node (lf 1107986125593821334) (lf 109963377180726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906709733) (lf 1062939679260966924) (lf 15906709733) (lf 15906709733)) (lf 3359023) (lf 98966650126366)) (node (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (lf 139104396091627) (lf 810737553593761820) (lf 7084360464600666636328))))) (node (node (node (node (node (lf 1204357) (lf 7084369471799921393704) (lf 1204357) (lf 1204357)) (node (lf 12819226783) (lf 9150548940839411433544) (lf 12819226783) (lf 12819226783)) (lf 139104396091621) (lf 10469531676)) (node (node (lf 990895282651873428) (lf 9150404810258172526636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1679437) (lf 9372063014101892137072) (lf 1679437) (lf 1679437)) (lf 136905641320629) (lf 1117009263874179139)) (node (node (lf 11068532865973856059428) (lf 9298059828740921819182) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 2056415) (lf 15838576654) (lf 2056415) (lf 2056415)) (lf 9445872513900345131196) (lf 117658213859356)) (node (node (lf 532535) (lf 116560447045686) (lf 532535) (lf 532535)) (node (lf 15906676933) (lf 107762072289348) (lf 15906676933) (lf 15906676933)) (lf 3473729) (lf 100066161770526))) (node (node (node (lf 2617368583) (lf 7527172394363048755240) (lf 2617368583) (lf 2617368583)) (node (lf 1613893) (lf 9372026965513663807564) (lf 1613893) (lf 1613893)) (lf 69826438324271) (lf 12080930868)) (node (node (lf 1368227) (lf 7896107278036934131756) (lf 1368227) (lf 1368227)) (node (lf 1513262256791060552) (lf 2056272) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 69826975031351) (lf 6420223628153316507676)) (node (node (lf 1071961176664260774) (lf 8855446057362144362542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980353181) (lf 2097302) (lf 16980353181) (lf 16980353181)) (lf 141304359002361) (lf 8855446047466539712540)) (node (node (lf 94905178124558540946620442) (lf 9372062982216054931510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638257863) (lf 1153055660864077932) (lf 15638257863) (lf 15638257863)) (lf 3244369) (lf 9371846796239801221150))) (node (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (node (lf 1630279) (lf 139653010145376) (lf 1630279) (lf 1630279)) (lf 62129856946257) (lf 12885450816)) (node (node (lf 8412526040113556504708) (lf 8265105209906579554348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1098999269653250196) (lf 17181925388) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9372063017957968363734) (lf 8264916049926136627228)) (node (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 17248821469) (lf 134151559610406) (lf 17248821469) (lf 17248821469)) (lf 9482770506747171700928) (lf 9297915704756752678942)) (node (node (lf 4362575917) (lf 131954281152576) (lf 4362575917) (lf 4362575917)) (lf 136905372803303) (lf 3211625) (lf 9298113863140357341214))) (node (node (node (lf 118209782210711) (lf 9372062974519473537064) (lf 118209782210711) (lf 118209782210711)) (node (lf 57729259987013) (lf 9298276022413756923988) (lf 57729259987013) (lf 57729259987013)) (lf 7986913395) (lf 13691805772)) (node (node (lf 7046766629) (lf 100067235512366) (lf 7046766629) (lf 7046766629)) (node (lf 6510256201) (lf 1130533264412213352) (lf 6510256201) (lf 6510256201)) (lf 140754200477940) (lf 9150404801462079504412)) (node (node (lf 1098981675319574676) (lf 9150593965840568942644) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8929278100447367282850) (lf 130857453863016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079) (lf 7379481342685233922078)) (node (node (lf 9298023808193998979228) (lf 9298239982621621616704) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040960235) (lf 3375485) (lf 7084324435803647606824)))) (node (node (node (node (lf 1335431) (lf 8264961092519480180776) (lf 1335431) (lf 1335431)) (node (lf 1581121) (lf 9372026963314640552008) (lf 1581121) (lf 1581121)) (lf 139104127590605) (lf 1144003926019784732)) (node (node (lf 1302685) (lf 7527136367765052981292) (lf 1302685) (lf 1302685)) (node (lf 59928551661581) (lf 2056206) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028069) (lf 1135024762163740739)) (node (node (lf 130303739125925) (lf 116559910174766) (lf 130303739125925) (lf 130303739125925)) (node (lf 2056395) (lf 11007066148) (lf 2056395) (lf 2056395)) (lf 2089087) (lf 138548935098396)) (node (node (lf 4362510377) (lf 136351656640566) (lf 4362510377) (lf 4362510377)) (node (lf 15369543845) (lf 1062977065341255784) (lf 15369543845) (lf 15369543845)) (lf 3195205) (lf 9297978755151535980574))) (node (node (node (lf 13355901063) (lf 8855337967672552390696) (lf 13355901063) (lf 13355901063)) (node (lf 97926681115943859833552900) (lf 131955623329876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 140203907735783) (lf 1080962874132160564)) (node (node (lf 29140078370853) (lf 8265060173910305767468) (lf 29140078370853) (lf 29140078370853)) (node (lf 16309199059) (lf 16846258284) (lf 16309199059) (lf 16309199059)) (lf 136905775538359) (lf 92369446043676)) (node (node (lf 1433769) (lf 7084369478396991160372) (lf 1433769) (lf 1433769)) (node (lf 6510338079) (lf 127554355527716) (lf 6510338079) (lf 6510338079)) (lf 141304358969585) (lf 9298239962830412316700)) (node (node (lf 1548443) (lf 7896107289032050409536) (lf 1548443) (lf 1548443)) (lf 16040911015) (lf 3490139) (lf 9371864810638310735902))) (node (node (node (lf 117108525670533) (lf 9150539916047970631720) (lf 117108525670533) (lf 117108525670533)) (node (lf 98531217821732469624815622) (lf 138555109113976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1657386792662171728) (lf 1116998268757762112)) (node (node (lf 88859811120682653817520134) (lf 9371909854331165917228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1108007568553951430) (lf 16845553812) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121147509) (lf 95667980976156)) (node (node (lf 16308953267) (lf 9371846808334429126708) (lf 16308953267) (lf 16308953267)) (node (lf 106994141370981130044981282) (lf 13153992772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023) (lf 6715389548831227346974)) (node (node (lf 8389107765) (lf 7896161332227578953792) (lf 8389107765) (lf 8389107765)) (lf 136905372803301) (lf 3457393) (lf 9371909846634584522782))) (node (node (node (lf 963870386419851410) (lf 7895990184446622285868) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 5436416069) (lf 9150593984532266614870) (lf 5436416069) (lf 5436416069)) (lf 16577880243) (lf 15033720928)) (node (node (lf 15637749925) (lf 7527136368864564609070) (lf 15637749925) (lf 15637749925)) (node (lf 794697) (lf 1212428) (lf 794697) (lf 794697)) (lf 1024123) (lf 7822284264148849655836)) (node (node (lf 7986405415) (lf 7379562420672666271798) (lf 7986405415) (lf 7986405415)) (node (lf 7047258181) (lf 17181802604) (lf 7047258181) (lf 7047258181)) (lf 3260709) (lf 7895990176750040891422)) (node (node (lf 4362592287) (lf 8855355999663247949896) (lf 4362592287) (lf 4362592287)) (lf 16040943787) (lf 3506557) (lf 8264916056523206393896)))) (node (node (node (node (lf 1089541) (lf 7379562412976084877352) (lf 1089541) (lf 1089541)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (lf 9298240007368016167116) (lf 10940039198)) (node (node (lf 1581213) (lf 8265006130714777223212) (lf 1581213) (lf 1581213)) (node (lf 1062970472097464516) (lf 2056342) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 136905641205941) (lf 6346391615862070296604)) (node (node (lf 130304812884133) (lf 136351119769646) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101305037) (lf 15838904428) (lf 15101305037) (lf 15101305037)) (lf 141304358953199) (lf 9150539909450900865052)) (node (node (lf 991285) (lf 9150539923744552026166) (lf 991285) (lf 991285)) (node (lf 7986864231) (lf 1153051257985663012) (lf 7986864231) (lf 7986864231)) (lf 3162439) (lf 7896071241543333707806))) (node (node (node (lf 42334217805837) (lf 7822338313941447966760) (lf 42334217805837) (lf 42334217805837)) (node (lf 125908377247941) (lf 123159664394326) (lf 125908377247941) (lf 125908377247941)) (lf 1144046262788374758) (lf 1144013269854871604)) (node (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1744981) (lf 16846323828) (lf 1744981) (lf 1744981)) (lf 136905775440087) (lf 9297915703657241051164)) (node (node (lf 1417385) (lf 9150404814656219037748) (lf 1417385) (lf 1417385)) (node (lf 15101321431) (lf 135250937036836) (lf 15101321431) (lf 15101321431)) (lf 141304224751857) (lf 6420223629252828135454)) (node (node (lf 1564827) (lf 9371846814931498893376) (lf 1564827) (lf 1564827)) (lf 1908841) (lf 3408225) (lf 131951999451166))) (node (node (node (lf 954848892909928580) (lf 9150548923247225389096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 127008023044231) (lf 8855401042256591503444) (lf 127008023044231) (lf 127008023044231)) (lf 16175194349) (lf 1144019866924638272)) (node (node (lf 127005875364007) (lf 9371954890327439704108) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108007568553853078) (lf 1130533259983028262) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991349) (lf 9371729701549977747484)) (node (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876131) (lf 127556637229126) (lf 1876131) (lf 1876131)) (lf 3244303) (lf 7895981169550786134046)) (node (node (lf 12953559221) (lf 9371900858127027437632) (lf 12953559221) (lf 12953559221)) (lf 136905372803241) (lf 3277173) (lf 9371954882630858309662))) (node (node (node (lf 253979) (lf 7379508371979579588652) (lf 253979) (lf 253979)) (node (lf 128106595147973) (lf 9372026971011221946454) (lf 128106595147973) (lf 128106595147973)) (lf 68727597867093) (lf 16644333688)) (node (node (lf 11611234443) (lf 8265006131814288850990) (lf 11611234443) (lf 11611234443)) (node (lf 12765696389844098957338) (lf 2097164) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 2056435) (lf 9371810766343270563868)) (node (node (lf 855784546461073558) (lf 8265006136212335362102) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564549) (lf 17181868148) (lf 7852564549) (lf 7852564549)) (lf 3309863) (lf 9297942726354516951070)) (node (node (lf 4228243487) (lf 123158724870216) (lf 4228243487) (lf 4228243487)) (lf 68727060930605) (lf 3408255) (lf 95668786282536)))) (node (node (node (node (lf 11074183301) (lf 8265006128515753967656) (lf 11074183301) (lf 11074183301)) (node (lf 1614019) (lf 139651667968076) (lf 1614019) (lf 1614019)) (lf 9298226494919463764140) (lf 11544059948)) (node (node (lf 123158188507292) (lf 9371810775139363586092) (lf 123158188507292) (lf 123158188507292)) (node (lf 129757137707204) (lf 13154607172) (lf 129757137707204) (lf 129757137707204)) (lf 139104664330421) (lf 8264852999531353325596)) (node (node (lf 11142328850567594852390) (lf 9371900848231422787630) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16980353237) (lf 2097300) (lf 16980353237) (lf 16980353237)) (lf 9445881521099734106302) (lf 8855401011470265925660)) (node (node (lf 516157) (lf 9371909859828724056118) (lf 516157) (lf 516157)) (node (lf 7986798631) (lf 1153030369411907652) (lf 7986798631) (lf 7986798631)) (lf 3293511) (lf 109961766567966))) (node (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (node (lf 7822338331541218279556) (lf 139652339056726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1144046262788341934) (lf 1116992774085738550)) (node (node (lf 125906229436549) (lf 139649520484396) (lf 125906229436549) (lf 125906229436549)) (node (lf 990909030104334484) (lf 16844439564) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421687) (lf 6715389547731715719196)) (node (node (lf 1581225) (lf 7822284277342989189172) (lf 1581225) (lf 1581225)) (node (lf 17114587295) (lf 11140726822) (lf 17114587295) (lf 17114587295)) (lf 141304224686273) (lf 92369580261406)) (node (node (lf 2056371) (lf 9150503900445091135552) (lf 2056371) (lf 2056371)) (lf 108807751488355205487820840) (lf 3539297) (lf 7896161313535881281566))) (node (node (node (lf 118208171532435) (lf 9150593959243499175976) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575395639430) (lf 8855446078252865290324) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177961) (lf 1080973869248479299)) (node (node (lf 1384489) (lf 98967723868206) (lf 1384489) (lf 1384489)) (node (lf 6510272585) (lf 1130534361507938372) (lf 6510272585) (lf 6510272585)) (lf 141303956300009) (lf 7084369465202851627036)) (node (node (lf 134702859460757) (lf 139650057355316) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990891) (lf 15570108496) (lf 1990891) (lf 1990891)) (lf 3490077) (lf 9297933719155262193694)) (node (node (lf 16980091061) (lf 9371909865326282195008) (lf 16980091061) (lf 16980091061)) (lf 8855486620552901755048) (lf 3277175) (lf 9298275992726942973982))) (node (node (node (lf 1269899) (lf 9297969755648862617644) (lf 1269899) (lf 1269899)) (node (lf 15570903238) (lf 9298240000213807661152) (lf 15570903238) (lf 15570903238)) (lf 112434528969722038816768052) (lf 17046986878)) (node (node (lf 15771984011) (lf 9371810776238875213870) (lf 15771984011) (lf 15771984011)) (node (lf 2056413) (lf 13153894414) (lf 2056413) (lf 2056413)) (lf 1711436586065756220) (lf 112160655638556)) (node (node (lf 1107989974220062870) (lf 112162400469046) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443580645) (lf 10066984974) (lf 16443580645) (lf 16443580645)) (lf 3359035) (lf 8855247890182446678046)) (node (node (lf 17114341567) (lf 139651399532616) (lf 17114341567) (lf 17114341567)) (lf 132507057873101) (lf 819740898585133084) (lf 7379508369780556333096))))) (node (node (node (node (node (lf 1335429) (lf 7379517376979811090472) (lf 1335429) (lf 1335429)) (node (lf 17114325167) (lf 9371909869724328706120) (lf 17114325167) (lf 17114325167)) (lf 132507057823949) (lf 954848888547205148)) (node (node (lf 1302559) (lf 9297978762848117375020) (lf 1302559) (lf 1302559)) (node (lf 59928820162629) (lf 9372081028500401651824) (lf 59928820162629) (lf 59928820162629)) (lf 139104664576213) (lf 1135023662652096579)) (node (node (lf 11068532865973856059404) (lf 9371846805035894243374) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1826971) (lf 15972810766) (lf 1826971) (lf 1826971)) (lf 9445872513900345000124) (lf 123155772080156)) (node (node (lf 450601) (lf 117659958689846) (lf 450601) (lf 450601)) (node (lf 15906676901) (lf 1062957274131955780) (lf 15906676901) (lf 15906676901)) (lf 3506497) (lf 7896026205547059920926))) (node (node (node (lf 4764852231) (lf 109962437656616) (lf 4764852231) (lf 4764852231)) (node (lf 97926090784102505085681668) (lf 9372081008709192351820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438291503) (lf 12080144436)) (node (node (lf 1400995) (lf 8265042159511796252716) (lf 1400995) (lf 1400995)) (node (lf 1513271052884082760) (lf 15570526312) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 113038991888536552793096246) (lf 6641584557038233780252)) (node (node (lf 11745468585) (lf 9150593962542034059310) (lf 11745468585) (lf 11745468585)) (node (lf 1826911) (lf 91270471270436) (lf 1826911) (lf 1826911)) (lf 141304359002353) (lf 9150593952646429409308)) (node (node (lf 1564861) (lf 9372080996614564446262) (lf 1564861) (lf 1564861)) (lf 15638257831) (lf 3293521) (lf 112160789856286))) (node (node (node (lf 117108525670547) (lf 7896161319033439420456) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736550504451858498) (lf 136355548954736) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 62129856913489) (lf 954868685058244672)) (node (node (lf 1368103) (lf 8855401020266358947884) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 138001863180302) (lf 1761367) (lf 1761367)) (lf 9150697582724241866934) (lf 8855211860285916020764)) (node (node (lf 12282405043) (lf 7822320306140008218676) (lf 12282405043) (lf 12282405043)) (node (lf 140752589668572) (lf 135251071254566) (lf 140752589668572) (lf 140752589668572)) (lf 9482770506746634698944) (lf 9371702681051725103134)) (node (node (lf 4362575901) (lf 136352327729216) (lf 4362575901) (lf 4362575901)) (lf 132506789404873) (lf 3285391) (lf 9371900839435329765406))) (node (node (node (lf 118209782145159) (lf 9372080988917983051816) (lf 118209782145159) (lf 118209782145159)) (node (lf 5436416071) (lf 9372062998708729348180) (lf 5436416071) (lf 5436416071)) (lf 16577896691) (lf 1080976068271767619)) (node (node (lf 11342766245) (lf 7896026214343152943150) (lf 11342766245) (lf 11342766245)) (node (lf 794709) (lf 140754334580840) (lf 794709) (lf 794709)) (lf 136905708437736) (lf 9371765730346996776988)) (node (node (lf 1098977826827436180) (lf 9298276004821570879540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876069) (lf 17181769832) (lf 1876069) (lf 1876069)) (lf 3522847) (lf 7527055295275178770462)) (node (node (lf 1564735) (lf 9372026958916594040896) (lf 1564735) (lf 1564735)) (lf 15906726091) (lf 3391869) (lf 7379472340983537303592)))) (node (node (node (node (lf 1204363) (lf 8855256902879259574312) (lf 1204363) (lf 1204363)) (node (lf 175926223028284) (lf 9372062992111659581512) (lf 175926223028284) (lf 175926223028284)) (lf 139104127590573) (lf 1144000075715338268)) (node (node (lf 15100797085) (lf 105564659515436) (lf 15100797085) (lf 15100797085)) (node (lf 12249124497688531386380) (lf 1269908) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 139104933028053) (lf 1135043453861691459)) (node (node (lf 12684992677) (lf 117659421818926) (lf 12684992677) (lf 12684992677)) (node (lf 1663131) (lf 11141283878) (lf 1663131) (lf 1663131)) (lf 14093884496544902529086) (lf 139648446742556)) (node (node (lf 532533) (lf 138550679928886) (lf 532533) (lf 532533)) (node (lf 1892455) (lf 140753864130676) (lf 1892455) (lf 1892455)) (lf 3227973) (lf 9371765731446508404766))) (node (node (node (lf 13356032135) (lf 9298059825442386935848) (lf 13356032135) (lf 13356032135)) (node (lf 117111747322053) (lf 136353669906516) (lf 117111747322053) (lf 117111747322053)) (lf 140203907735727) (lf 1135006073083625524)) (node (node (lf 88255274414894044227608610) (lf 9371864818334892130348) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14295916691) (lf 15973179502) (lf 14295916691) (lf 14295916691)) (lf 140204444672231) (lf 7822176177757792567324)) (node (node (lf 16174669993) (lf 7379517383576880857140) (lf 16174669993) (lf 16174669993)) (node (lf 8523604055) (lf 129753378816036) (lf 8523604055) (lf 8523604055)) (lf 141304358969569) (lf 9372026939125384740892)) (node (node (lf 2056381) (lf 8855337980866691924032) (lf 2056381) (lf 2056381)) (lf 16577781959) (lf 3539291) (lf 116558836432926))) (node (node (node (lf 117110136348821) (lf 9298113868637915480104) (lf 117110136348821) (lf 117110136348821)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (lf 1657386792662138960) (lf 1135012670153392192)) (node (node (lf 100617059377319) (lf 8855446056262632734764) (lf 100617059377319) (lf 100617059377319)) (node (lf 999917328870719638) (lf 17181081723) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121147497) (lf 7895990175650529263644)) (node (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1892581) (lf 127556503011396) (lf 1892581) (lf 1892581)) (lf 3514795) (lf 7527046288075924013086)) (node (node (lf 4094009373) (lf 8265096213702441074752) (lf 4094009373) (lf 4094009373)) (lf 136904835899593) (lf 3482023) (lf 8855446048566051340318))) (node (node (node (lf 963870385950048390) (lf 8264925065921484406828) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729796874309) (lf 9298167937122211463254) (lf 57729796874309) (lf 57729796874309)) (lf 16309182643) (lf 15033172035)) (node (node (lf 127554691580068) (lf 105564793733166) (lf 127554691580068) (lf 127554691580068)) (node (lf 991329) (lf 11006148620) (lf 991329) (lf 991329)) (lf 1040507) (lf 7896071240443822080028)) (node (node (lf 135801968418967) (lf 105565330604086) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047258149) (lf 134156391448686) (lf 7047258149) (lf 7047258149)) (lf 3309861) (lf 8264925058224903012382)) (node (node (lf 8523358271) (lf 9298077857433082495048) (lf 8523358271) (lf 8523358271)) (lf 9224444023324234301610) (lf 3539325) (lf 9150359772062875484200)))) (node (node (node (node (lf 2483134469) (lf 105564391079976) (lf 2483134469) (lf 2483134469)) (node (lf 581699) (lf 131955086458956) (lf 581699) (lf 581699)) (lf 9298240007368016167084) (lf 10603749406)) (node (node (lf 1843357) (lf 8855301941074556616748) (lf 1843357) (lf 1843357)) (node (lf 120960038027460) (lf 11007123492) (lf 120960038027460) (lf 120960038027460)) (lf 136905641074869) (lf 6420178592157042720796)) (node (node (lf 1062952877763674276) (lf 138550143057966) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16980386013) (lf 15973122158) (lf 16980386013) (lf 16980386013)) (lf 141304358953151) (lf 9298113862040845713436)) (node (node (lf 532521) (lf 9371900852629469298742) (lf 532521) (lf 532521)) (node (lf 7449927751) (lf 1153052357497307172) (lf 7449927751) (lf 7449927751)) (lf 3211591) (lf 8265006123018195828766))) (node (node (node (lf 9887797121270128132100) (lf 8265060171711282511912) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 117111747289221) (lf 131955757547606) (lf 117111747289221) (lf 117111747289221)) (lf 9372026984762366017710) (lf 864791194952532022)) (node (node (lf 125906229469349) (lf 131952938975276) (lf 125906229469349) (lf 125906229469349)) (node (lf 7852433477) (lf 16510050422) (lf 7852433477) (lf 7852433477)) (lf 136905775440055) (lf 9371702679952213475356)) (node (node (lf 16174653609) (lf 9297978767246163886132) (lf 16174653609) (lf 16174653609)) (node (lf 17114603743) (lf 17181212708) (lf 17114603743) (lf 17114603743)) (lf 141304224751841) (lf 6641584558137745408030)) (node (node (lf 2056383) (lf 112163071557696) (lf 2056383) (lf 2056383)) (lf 66528037642281) (lf 3473761) (lf 136350046027806))) (node (node (node (lf 954862087519248530) (lf 9298122875837170237480) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1035945575462789314) (lf 9150548947436481200212) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16175194345) (lf 13422362691)) (node (node (lf 8486322024707362447522) (lf 9298239971626505338924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839167561) (lf 138001863278660) (lf 5839167561) (lf 5839167561)) (lf 991337) (lf 7084360458003596869660)) (node (node (lf 134702322573477) (lf 131953475846196) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925351) (lf 129755660517446) (lf 1925351) (lf 1925351)) (lf 3375389) (lf 8264916051025648255006)) (node (node (lf 16980123837) (lf 8265105220901695832128) (lf 16980123837) (lf 16980123837)) (lf 136904835670185) (lf 3162487) (lf 9150666011339979096094))) (node (node (node (lf 1286299) (lf 98967589650476) (lf 1286299) (lf 1286299)) (node (lf 127556839325892) (lf 9298276023513268551766) (lf 127556839325892) (lf 127556839325892)) (lf 68727597867061) (lf 16643981379)) (node (node (lf 15772000427) (lf 8855301942174068244526) (lf 15772000427) (lf 15772000427)) (node (lf 1827037) (lf 1212430) (lf 1827037) (lf 1827037)) (lf 2056427) (lf 109961632350236)) (node (node (lf 1107989974220161190) (lf 8855301946572114755638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852564517) (lf 107762072190988) (lf 7852564517) (lf 7852564517)) (lf 3391789) (lf 9371729702649489375262)) (node (node (lf 8523341871) (lf 131954818023496) (lf 8523341871) (lf 8523341871)) (lf 62129722466349) (lf 3506559) (lf 7895990182247599030312)))) (node (node (node (node (lf 13221666949) (lf 8855301938875533361192) (lf 13221666949) (lf 13221666949)) (node (lf 1630403) (lf 8855392030659290234956) (lf 1630403) (lf 1630403)) (lf 9298240007367613317292) (lf 11678277678)) (node (node (lf 303139) (lf 7527172396562072010796) (lf 303139) (lf 303139)) (node (lf 53331750395977) (lf 16845930564) (lf 53331750395977) (lf 53331750395977)) (lf 9298276040563618513108) (lf 9150296715071022415900)) (node (node (lf 16040452267) (lf 8855401021365870575662) (lf 16040452267) (lf 16040452267)) (node (lf 14832803997) (lf 11141300262) (lf 14832803997) (lf 14832803997)) (lf 9445881521099733975230) (lf 9150548916650155622428)) (node (node (lf 516147) (lf 8855446061760190873654) (lf 516147) (lf 516147)) (node (lf 6912794663) (lf 1153051260133146692) (lf 6912794663) (lf 6912794663)) (lf 3457357) (lf 7896107270340352737310))) (node (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144045712696983726) (lf 1116992771199623222)) (node (node (lf 8412526040113757855906) (lf 7896161321232462676012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1098999269653364884) (lf 138001863180300) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310323415) (lf 7527046286976412385308)) (node (node (lf 1974441) (lf 9150449850652492824628) (lf 1974441) (lf 1974441)) (node (lf 1843297) (lf 127554489745446) (lf 1843297) (lf 1843297)) (lf 141304224555201) (lf 8264898036627138740254)) (node (node (lf 2056347) (lf 116561118134336) (lf 2056347) (lf 2056347)) (lf 108807751456828358694338600) (lf 3195235) (lf 8265096195010743402526))) (node (node (node (lf 118209782145171) (lf 9298167911833444024360) (lf 118209782145171) (lf 118209782145171)) (node (lf 1646665) (lf 9298167936022699835476) (lf 1646665) (lf 1646665)) (lf 17248952557) (lf 1135017065582231619)) (node (node (lf 2751782949) (lf 7896017207143898185774) (lf 2751782949) (lf 2751782949)) (node (lf 794711) (lf 1130538759554515012) (lf 794711) (lf 794711)) (lf 141303956283625) (lf 100066027552796)) (node (node (lf 134702322458773) (lf 9150548929844295155764) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925315) (lf 15972810832) (lf 1925315) (lf 1925315)) (lf 3522845) (lf 9371720695450234617886)) (node (node (lf 12684992669) (lf 9150593972437638709312) (lf 12684992669) (lf 12684992669)) (lf 9150666052579047833768) (lf 3309943) (lf 9372062969021915398174))) (node (node (node (lf 1286173) (lf 9371756731943835041836) (lf 1286173) (lf 1286173)) (node (lf 15570903236) (lf 9372026976508780085344) (lf 15570903236) (lf 15570903236)) (lf 112434676557187076642734132) (lf 17046683715)) (node (node (lf 8633859947400709554314) (lf 109962840309806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810587) (lf 13288128526) (lf 1810587) (lf 1810587)) (lf 1711436586065690684) (lf 8855355975473992138780)) (node (node (lf 4362526773) (lf 8265060179407863906358) (lf 4362526773) (lf 4362526773)) (node (lf 15638241477) (lf 130851950936078) (lf 15638241477) (lf 15638241477)) (lf 3522875) (lf 9150395795362336374814)) (node (node (lf 12819292335) (lf 8855392028460266979400) (lf 12819292335) (lf 12819292335)) (lf 139104127639757) (lf 864780749122306076) (lf 7896017203845363302440))))) (node (node (node (node (node (lf 1138823) (lf 7527091329569755938856) (lf 1138823) (lf 1138823)) (node (lf 17114325151) (lf 9298167929425630068808) (lf 17114325151) (lf 17114325151)) (lf 139104396091597) (lf 1116978477548462108)) (node (node (lf 1288081174635470874) (lf 9371765739143089799212) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 44535388872717) (lf 2056204) (lf 44535388872717) (lf 44535388872717)) (lf 139104664576181) (lf 1144030862041055299)) (node (node (lf 11611234469) (lf 112161863598126) (lf 11611234469) (lf 11611234469)) (node (lf 1728715) (lf 2097166) (lf 1728715) (lf 1728715)) (lf 9445872513899808129212) (lf 131951865233436)) (node (node (lf 8120623145) (lf 123157516910646) (lf 8120623145) (lf 8120623145)) (node (lf 16443547845) (lf 1062958373643583558) (lf 16443547845) (lf 16443547845)) (lf 3522881) (lf 8264961087021922041886))) (node (node (node (lf 4765048839) (lf 7822320299542938452008) (lf 4765048839) (lf 4765048839)) (node (lf 97926681079912863791333380) (lf 117661971955796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13503521126143666995246) (lf 954862087988478004)) (node (node (lf 1466531) (lf 9298059827641410191404) (lf 1466531) (lf 1466531)) (node (lf 1513271053890756680) (lf 16846225512) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 140204444672243) (lf 6715371533333206204444)) (node (node (lf 12953444525) (lf 9298167915131978907694) (lf 12953444525) (lf 12953444525)) (node (lf 6510338135) (lf 108862657576996) (lf 6510338135) (lf 6510338135)) (lf 141304359002337) (lf 9298167905236374257692)) (node (node (lf 1548467) (lf 7527172407557188288576) (lf 1548467) (lf 1548467)) (lf 16577847527) (lf 3359067) (lf 8265060166213724373022))) (node (node (node (lf 117110136283283) (lf 8265096200508301541416) (lf 117110136283283) (lf 117110136283283)) (node (lf 12027664485213765386246) (lf 138554572243056) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 62129722695761) (lf 963875884313002048)) (node (node (lf 30239724216359) (lf 9150548925446248644652) (lf 30239724216359) (lf 30239724216359)) (node (lf 7986667591) (lf 17181925390) (lf 7986667591) (lf 7986667591)) (lf 9372058511608756486326) (lf 9297933718055750565916)) (node (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 843877) (lf 17181229094) (lf 843877) (lf 843877)) (lf 9482770504547611443392) (lf 6420241643651337650206)) (node (node (lf 8389140541) (lf 138551351017536) (lf 8389140541) (lf 8389140541)) (lf 136904835915977) (lf 3309935) (lf 8855401012569777553438))) (node (node (node (lf 819742003734659206) (lf 7084333445201925619756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 57729796874311) (lf 9372081013107238862932) (lf 57729796874311) (lf 57729796874311)) (lf 16443662515) (lf 14227767363)) (node (node (lf 128104447402149) (lf 8264961095818015064110) (lf 128104447402149) (lf 128104447402149)) (node (lf 696393) (lf 1130537662727225452) (lf 696393) (lf 696393)) (lf 140754200477928) (lf 7379562406379015110684)) (node (node (lf 1098981675319459988) (lf 9372062981116543303732) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7315726437) (lf 130857722298476) (lf 7315726437) (lf 7315726437)) (lf 3195173) (lf 95668115193886)) (node (node (lf 4362592311) (lf 9372062987713613070400) (lf 4362592311) (lf 4362592311)) (lf 15906726059) (lf 3416479) (lf 7822194198753371848744)))) (node (node (node (node (lf 1335443) (lf 9150404808059149271080) (lf 1335443) (lf 1335443)) (node (lf 1581247) (lf 116561923440716) (lf 1581247) (lf 1581247)) (lf 130307497500845) (lf 810737553727979550)) (node (node (lf 1581215) (lf 7822284272944942678060) (lf 1581215) (lf 1581215)) (node (lf 130305886871749) (lf 2056340) (lf 130305886871749) (lf 130305886871749)) (lf 139104933028021) (lf 1144050653250650179)) (node (node (lf 15906218149) (lf 123156980039726) (lf 15906218149) (lf 15906218149)) (node (lf 9224371956932425629850) (lf 13154549828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884496544902398014) (lf 7896161312436369653788)) (node (node (lf 8120705077) (lf 139650191573046) (lf 8120705077) (lf 8120705077)) (node (lf 7047274567) (lf 140753327276140) (lf 7047274567) (lf 7047274567)) (lf 3260741) (lf 105563719991326))) (node (node (node (lf 1006739467) (lf 9371846801737359360040) (lf 1006739467) (lf 1006739467)) (node (lf 125907840344261) (lf 138552693194836) (lf 125907840344261) (lf 125907840344261)) (lf 140203773485231) (lf 1135006070465912884)) (node (node (lf 88255274378863047984037892) (lf 116559775957036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16309215443) (lf 16846274670) (lf 16309215443) (lf 16309215443)) (lf 140204444672215) (lf 7895963154052764991516)) (node (node (lf 1581231) (lf 100067638165556) (lf 1581231) (lf 1581231)) (node (lf 6376054815) (lf 130852890460196) (lf 6376054815) (lf 6376054815)) (lf 141304358969537) (lf 9372080982320913285148)) (node (node (lf 1564851) (lf 9150485886046581620800) (lf 1564851) (lf 1564851)) (lf 16577781927) (lf 3318163) (lf 117658348077086))) (node (node (node (lf 117110136283269) (lf 8265105207707556298792) (lf 117110136283269) (lf 117110136283269)) (node (lf 118210990497927) (lf 139654889193596) (lf 118210990497927) (lf 118210990497927)) (lf 132507192107241) (lf 1135012667535679552)) (node (node (lf 100616656707719) (lf 9150593961442522431532) (lf 100616656707719) (lf 100616656707719)) (node (lf 1108007568553951382) (lf 1130511269750145062) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 991351) (lf 8264925057125391384604)) (node (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (node (lf 1925349) (lf 17181474884) (lf 1925349) (lf 1925349)) (lf 3547567) (lf 94568603549726)) (node (node (lf 8389107757) (lf 8855392024062220468288) (lf 8389107757) (lf 8389107757)) (lf 136904835899561) (lf 3195253) (lf 9150593953745941037086))) (node (node (node (lf 963870386419851398) (lf 9297942734051098345516) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 7047028805) (lf 9150666042126304673878) (lf 7047028805) (lf 7047028805)) (lf 9224480056519836713138) (lf 16107462768)) (node (node (lf 3154485291) (lf 7822284274044454305838) (lf 3154485291) (lf 3154485291)) (node (lf 991305) (lf 655372) (lf 991305) (lf 991305)) (lf 2072827) (lf 8265006121918684200988)) (node (node (lf 135802505322647) (lf 7822284278442500816950) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852630117) (lf 135255903092846) (lf 7852630117) (lf 7852630117)) (lf 3162407) (lf 8855220868584682405918)) (node (node (lf 4228309023) (lf 116561655005256) (lf 4228309023) (lf 4228309023)) (lf 1941613) (lf 3359103) (lf 9297933724652820332584)))) (node (node (node (node (lf 4630618117) (lf 7822284270745919422504) (lf 4630618117) (lf 4630618117)) (node (lf 614467) (lf 136353133035596) (lf 614467) (lf 614467)) (lf 8855504637150434525356) (lf 11275624488)) (node (node (lf 15101075613) (lf 9150449846254446313516) (lf 15101075613) (lf 15101075613)) (node (lf 129756131049668) (lf 11141341222) (lf 129756131049668) (lf 129756131049668)) (lf 139104664461525) (lf 6641539521041959993372)) (node (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 15101304989) (lf 16375775348) (lf 15101304989) (lf 15101304989)) (lf 141304358887615) (lf 9371900838335818137628)) (node (node (lf 991297) (lf 8855401025763917086774) (lf 991297) (lf 991297)) (node (lf 7449927719) (lf 8781541983078813581350) (lf 7449927719) (lf 7449927719)) (lf 3227975) (lf 8855301933377975222302))) (node (node (node (lf 1215997189164187654) (lf 9150503887250951602216) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 125907840311429) (lf 136353804124246) (lf 125907840311429) (lf 125907840311429)) (lf 1080995317913796782) (lf 12215148598)) (node (node (lf 99517413499013) (lf 136350985551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 134704470204565) (lf 16846340214) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983) (lf 6420241642551826022428)) (node (node (lf 1581229) (lf 7379562419573154644020) (lf 1581229) (lf 1581229)) (node (lf 17114587351) (lf 107763280150566) (lf 17114587351) (lf 17114587351)) (lf 141304224751809) (lf 6715371534432717832222)) (node (node (lf 1466539) (lf 7822338327135587500096) (lf 1466539) (lf 1466539)) (lf 62129453998121) (lf 3490145) (lf 138549069316126))) (node (node (node (lf 954862087519248516) (lf 9371909852132142661672) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1035937878814244998) (lf 9298122900026426048596) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17248952559) (lf 13423370312)) (node (node (lf 8486285992611741450374) (lf 9372026947921477763116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8120885333) (lf 1130531062973005892) (lf 8120885333) (lf 8120885333)) (lf 141303956300021) (lf 98966515908636)) (node (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990887) (lf 130855172161606) (lf 1990887) (lf 1990887)) (lf 3391773) (lf 8855211861385427648542)) (node (node (lf 12685058221) (lf 8855401031261475225664) (lf 12685058221) (lf 12685058221)) (lf 9150666052579048063176) (lf 3211639) (lf 9298239963929923944478))) (node (node (node (lf 1302683) (lf 7896017206044386557996) (lf 1302683) (lf 1302683)) (node (lf 13490503876) (lf 9372062999808240975958) (lf 13490503876) (lf 13490503876)) (lf 68727329169461) (lf 16912769148)) (node (node (lf 11745452171) (lf 9150449847353957941294) (lf 11745452171) (lf 11745452171)) (node (lf 1810643) (lf 11006148622) (lf 1810643) (lf 1810643)) (lf 2072701) (lf 8855337961075482624028)) (node (node (lf 1107989974220161174) (lf 9150449851752004452406) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778560549) (lf 9932767244) (lf 6778560549) (lf 6778560549)) (lf 3457325) (lf 7084360459103108497438)) (node (node (lf 8523341855) (lf 136352864600136) (lf 8523341855) (lf 8523341855)) (lf 68726792233005) (lf 3539327) (lf 8264925063722461151272)))) (node (node (node (node (lf 13221798021) (lf 9150449844055423057960) (lf 13221798021) (lf 13221798021)) (node (lf 1663171) (lf 8855446073854818779212) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 819754099167117364)) (node (node (lf 319523) (lf 109962706092076) (lf 319523) (lf 319523)) (node (lf 62128917192781) (lf 13288824902) (lf 62128917192781) (lf 62128917192781)) (lf 9298262528114529304756) (lf 9297870667660967264284)) (node (node (lf 16040452263) (lf 9150548926545760272430) (lf 16040452263) (lf 16040452263)) (node (lf 16980353229) (lf 15838920812) (lf 16980353229) (lf 16980353229)) (lf 9445881521099197104318) (lf 9298122869240100470812)) (node (node (lf 516139) (lf 9298167919530025418806) (lf 516139) (lf 516139)) (node (lf 16040927463) (lf 1153051260267364422) (lf 16040927463) (lf 16040927463)) (lf 3178833) (lf 8855337962174994251806))) (node (node (node (lf 14161207443) (lf 136350717116456) (lf 14161207443) (lf 14161207443)) (node (lf 8412670170696942895236) (lf 136354475212896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1974385) (lf 12885426211)) (node (node (lf 8412490009117514285188) (lf 8265096202707324796972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1098995421161226388) (lf 138004279394316) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323383) (lf 94568469331996)) (node (node (lf 1974465) (lf 9371810779537410097204) (lf 1974465) (lf 1974465)) (node (lf 193520556818512) (lf 129753513033766) (lf 193520556818512) (lf 193520556818512)) (lf 141303956250849) (lf 8855193846986918133790)) (node (node (lf 9224227824150015983770) (lf 117660629778496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 108807751488355205487591464) (lf 3260771) (lf 8855392005370522796062))) (node (node (node (lf 100615985488007) (lf 9298239969427482083368) (lf 100615985488007) (lf 100615985488007)) (node (lf 44535120453701) (lf 9371954912317672259668) (lf 44535120453701) (lf 44535120453701)) (lf 17248952553) (lf 13691543628)) (node (node (lf 57727112241189) (lf 9150395804158429397038) (lf 57727112241189) (lf 57727112241189)) (node (lf 712777) (lf 140750642700356) (lf 712777) (lf 712777)) (lf 1153058410315284712) (lf 7896026204447548293148)) (node (node (lf 846776247694688404) (lf 9371909858729212428340) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925283) (lf 2097232) (lf 1925283) (lf 1925283)) (lf 3359007) (lf 6715398556030482104350)) (node (node (lf 16980091053) (lf 9371954901322555981888) (lf 16980091053) (lf 16980091053)) (lf 9150666052578913616040) (lf 3187075) (lf 9372080983420424912926))) (node (node (node (lf 156134677913626) (lf 100067101294636) (lf 156134677913626) (lf 156134677913626)) (node (lf 15772262603) (lf 9298276029010826690656) (lf 15772262603) (lf 15772262603)) (lf 139104933028083) (lf 963886874261880899)) (node (node (lf 1417261) (lf 7896107279136445759534) (lf 1417261) (lf 1417261)) (node (lf 1827027) (lf 655374) (lf 1827027) (lf 1827027)) (lf 141304224719085) (lf 9298077833243826683932)) (node (node (lf 450613) (lf 9150503894947532996662) (lf 450613) (lf 450613)) (node (lf 15638241445) (lf 140748494503950) (lf 15638241445) (lf 15638241445)) (lf 3375425) (lf 9297969747952281223198)) (node (node (lf 12819292319) (lf 9150539933640156676168) (lf 12819292319) (lf 12819292319)) (lf 139104127639725) (lf 864776894858919964) (lf 8264952085320225423400))))))
set_option maxRecDepth 524288 in
private def p19301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed61c782488be330a4153426d850e09b22b8c4e908ca139a11ec383047900de01b85710191179e08f83ab01ad177e26d846e84b30ec412c45db89d62ed22ecc39117d117361ca8c548b8b0de42ef456f843615ba04ec09d180116fe2758c148b7313bc61040ad813a02b2058c09d016102060388080844b084c112422b842608aa043c073010d092e10a824a8193027c064450d89da1432287c4ed0a1d16262758bbc848f085412344fd89d613f2288c4ed0a2115962c485648abb16242ae45ab8b7216aa2dbc5b90b6d16762e6859c8b53179c2d445a78be2169a2d6c5c50bb5168e2ec85a2869716fc1a542f38b5a0bca2d3c5a705e516ae2d582f28b5316a4179435b86b610520b3c3a902cd30f60128c5e981b028461e42ab89e60aaa1cec027073906b619a81ac8a0f13bc2834c0389e230325f7c21b17dd147e10d8c02808301e4020446f89e611ba07ec0a501f9146627885188a3b13c428e450589e2147a06bc0a301ad035605180d4810701d404140c38142030a060c0a1018102f605080bc817f028405f423b843608ea120c21b04810fb627a83ec8a0713bc282450189de140a158c4ef0a01096610e8258829b029c0a6422184420ac2044c07701111426277850898df074427d423d843608f211cc21b047105c6014817098cb0eb46324c198402306260ec4f118392fb610d8bec978b0c7c5e24c6d836e06c40ba42578752095a635c3e308252eee0fe8bba98570cdc6024be981c213341cd8c2b077905c6051817117d131a604f81190191032e04f80ca98ab027c62f811918a9319e1f1851308652f7e0168bde98cb087401582c904b1318e18c82bc98130ca4604457b88aa0f6a0d1c5f10af6068a2a9c55318bd3186231859a98bf0e541244bfd86b610da5ebc0a317ad05e625b81788587028c5fe42bf857e0bdc1614573804e15ca168c4b705a108fe10d823e8aa700dc2a9859698670d3c21b45af860e0c04165459b8b3616bc252457398a615cc1cdc09f073515ce2b9859a8bc3129c1b145df81d2177a2eec27307b516f62f085bd069516be2d785dc8bbf116c1ec40d9814603622eac5df0ba90e6e1cd8c3298bb0f8c21b4c5b889e0e7c21b4c598aae158262bc0f9037d31562cd85730191314e10a8399058e092a628c11f17f515ce2d78572989f0c0414942d3874e131c1ad843c8453084c1b982b504510b4616882ff05a5313615482ce8adf11941c3836282f7086c2b7417982f206bc0bd4c4b886e10f4295851c8ae315c42a9c5d90aa53126001800100cd0956000806882cf087412a416582ce069c0b24c4780e613b419481f70a1e2ebc0434bd7805a2f5a037c2fb05ea080428e406b80de00240354c4589622ffa621c199032a24f220ec03900a1106620e834f083106b60d681a50a4e147a620c313053530fe2f485778b9a15da61ec38b018530ee0fe8172986f00e40344575986e15d261cc04d02c530960d18c250bc530de2f385f2986b086c1888313048115f62fb81a30b1215f2155c2ab08dd173e2f085ce986705ac065439d873a092610a82488ad715ac2e9c5c50ba530c60a281be985f00740294c2d81460eac1b14c2b887617022d2c5af0b4930a62c9859e88d30d8c2798469061d309e1cf83d8984b17c42bd42278426089a122c2150489164e2ef8592815f027405744f989d613e2136c21306d609b411345518aa215a2611c36b04de0ef2610c49b0a09307e01c8052983b0cec103851e98370c641168294983313c419b84c10a39305e03981ef010d2fce0f48bf2982b073c1fb84fc98270cfc608c20d0b6e16e42c24c0f89de0c6c2468508976b0fc45da4c0d83f6147a283c31f0a0d015e27785050a0e11941c0836280ab0154001805684b700ac12d4c0b89e2129c28e82ff08dd302619f8511180f17bc2d8425b843a0b241d6825a980b08142904c0386fa08e2600c36d015d2ffe100851a97fb0e9406c4bfb81460e9407480d697f30c6414c4bf7892a13925fac14502e92fce0e3820c8a4313c42904bf185520c3a5f7c383052209022b3c5670b852fb61c5801f0479159e2f0856697cb0e8c12b403180f600c212bc21d04ad119e0aa838908ce127a2afcbe50abd2fae1c2841697d30ebc06c4be78072019a5f2c5f10b610116025804500210aee18c82ba97c7087412d4be18b220cfa5efc21d0762096a5eec41f089515462ec855097b70c4c14a4bd989de141a2c5c5e10b152f5e1d880d897ab155c2d94bd38bce15d22c8c5e50b6515b62c885af0ad92f461ea827c8a3713c428d4bcf8b1617842e143df87c610521ebc3a107ad0f761ee834d07bd2f361ab835b08652f2e1a6834f0865172e2a685ea8a97152c2e54bbd839a2ef25e4c5ef0bc511d60e48474978f029405381be978b13bc0ef84110a1113ee27584fa88eb13ac23a84fa978716042abc5e70aad2f060e381c3114d087e10f8221061d2efe10e83a90056095a5dec3f309f92eee0a28bb981e2075c0df407f80e201fa2c3c5e50b0115be1c3823e8877177c2b7443988720d5421d454f8a9e161a2bcc5f10af12ede15482bc976b112c27e85c90bcb179c2f24bb38afe2ec62f8855e975f17d42b1c5b90ac517be2f885ee975b08345d5c5ef0be215fa2adc32b0f6915362a6855a975301c40e2807e974f01cc19581eb010d2e96522829f142d) (ReplayFast.packedGroup 6 0x71c27d4d578982148242dc197032a216a6aac48f0a663352361c1c503861b0a6a9c4090a662a7a680c1d71a02057a6a8c523096201bc2814a95983a10a454a421f843e015a6a7c3ef09fe040c05481609a9b101c2834d4b87aa13a2251c4a3175f2ebc0434d25814e34926a4c42d1839351e17a8ca881eb13d407a81be8173075c05c849302c135161f980ef020534ee69d807e9a8714ac6224bb39766021a69fc1d11a7e01fa6a0c049010534fe2e58c6e99a333442bbc5770ab134f601480d69a772f0c1064d399766083269bc1e903d61db269ac3d5190930ce1a68c329a6706dc0d481609a6305242374d2f82c2058c696c01b017d34ae2a585829a53079c10648ab87e622aa693c1490906302a68cc04d1a3130ae2578c2a9a4b051c0084d2389261382690c319045a341e68382b89a3f0c840414d11897e344268ec00117c609ea68dc27f050203f22e3c149037d16962d285c69a330c740414d17837e2f1c07a8362801b00340364d158676081c2904d1388620d8a688c4bb06c5343e07a8c909a1b10bc6484d0b83fe06fa684c2030245341e18382929a0b0fc427e40d386c612d406981749a07051464f4d01836e0452640c153022912d625584b506c530fe0a28c808b43074461f425f84be1682604c4ed181100de01180368aa700942a94c39892a30e2656c1f5195933fe0e4807e984703846114c9f83ae327a287c1cd0809128e198850e83e307c42514a9f83b62a7a040c1d101010d76074835c996f0c8c65b45dd874617722e2c3a50b892a461c38a908537007c14d453d83aa14f266ac32319a909660168258981b007c6064cfd83ee2ec467bc331010d33c614f833e8097012c0414c39828a30e2639c5ed0a9e2fca287c1f70a1d31460e88c078aae01fa5f4c1d100fd128e19684a297c30cd4100851c95730c4c1a24ab58a563072558c32f010d2ab6603850e95530cec103851c953f123c2804a9b8822141a54bc205085a146a2f0c4ad0bc12a56103833b183a147421585e08523081c5f4428f851e0a441874a91803a31ca546c45319e12a261f183a908651736116827c8b5b12342814599804e17321bbc01906ee02ba2b3c3050366149c28243938ace0272184cbe109f9004e5548a9706f2036c22d8a8d074a0f64264835d04ba0c141848a91005205c462880d9156a2ab40b483930b320b14165821d04e633dc54d80130b1e2ac426e8ab88b332a241d28be3153e0b1c6288aad0726132454f802518a616642d68ab9094a13742318ab0951b036c5468a9519f7006c67c4c8f803e33e254bca9715512a962298cfa952f2a5c6478aa4952f036c67c801b15192a5654a80dd152d33ee1d5811f18b9323e0718a9486bb116c1d28cee80f7116c1bc8c8e80f301e403d835d06be004267cc10f197933de03c807b014600b4008403782320e5c01b4bcf87722f3c1364cf583a213f2645c02d191533ce2bb858299e30ea462e4cef86f20f6a62dc3e318b533b629185028aa311fc23740358aa200d2061c01b0185319e1cf843288a311441d38c66883b007420e45b98636076c2dc4405806602021fdc3fb080a0d8a675c38307020ae265bc533196d33a619c84b700c60b3a673c53303c20c8c66a8bd908fe337a672c4f519c70fa4187405b80b601840084ce1865213b403885a8818705740614cdf88060fe41b14cdd890e12641b14cdb84fa09dc1d18be297ab2f5419f4cd9849a09d23ccc32906561e6266bc31d0a6a123466ac1e10a05334e1918cb699a3070c65c40c38712030a667c205199b12bc19b851c999310b46644ccb866a14b4664c2050a092eae5d5850e8a7b0c5429e4cc7875e0352662c1d517b1330e2108cc183ee0cc42884cbf839e073437c4cbd870a02fa2f4c3f30bd213f229ec53d17b132ee258851c8bd303bc2f185e90af215dc2a5811b0206037c2244cb981de041265bc1e117b132d629a8cb3891e140a61dc0d1187532c60f6850e88e717b42394caf839611dc27d4cad88421442655c14502c5328e2468ca299530c0414c40cf819e05ca653c58709f9329618382989947077c29a83150a0532861d580d4993f02cc0b04c9d88122f625f3c02b17cd2f361d38bcc987f0fcc2c48c3f02050bc615482b8851b0bc4146447388e631ba395c3f70e55128e251850e97972f2c64dc39f07b53266250850e817b0e2405e423d803a08f22eec37d0bb908a600c80b10ada08a264bc3350a39308e1c88c2297fb0d5c5fe4c958afe08325ddc38b1775030600d838902ba0302649c38b003e0902611c4d518452eee00f823e81cf039c5dd40b182a20dd40584c9184fe0fb2647c3a307b532360a2817699170ec406b4c89828a07f40bb4c8785ea0b3a642c37f017d2eee1d2837f01b2035c0608bbb017d320e1c580c085370e2c05f4297852e0be414d4c8183fe05da5dec47f06c5163e2318229094a16b42c745a1802e0a1c15285a10b3e162c2c98bbc98ff05140af4c7d875e035a63dc2b702c131e60a582aa98ef1254249824098eb30a41244c73856e0902638c2ed05ba29ba62fc33d013531561bc83d8984f0e7461482a2984311546134c15840206fa5e6cbcd098d300618a82b087830ea45f1404798520a92020c047008109b600b826c877f0c1c14a434787820d1c1df4be986760222018c28100612ef611383470491)) (q (ReplayFast.packedGroup 6 0x227426c83cd06f20df445048a386522ab2450c3f3026e313c45588a505ba0b944518e2511412e7618c82b891570bac17382df117e3894461489d87960f345c9809907e60fc4455813705d62272455c13711552e4e1bc884989b62daa41acb9301ba2e62178c3cf06fa0de41e5837f079a136426d8e27106a313c17847e9801236ea2b6cb5918ca2c8a178c4db09b20f341bf83cb06f20df41e78e27106a15b45ce83f310920b945ce83f3109204dc3f287e705b60c6417887e8909304dc3f5456d89b613641e6837f07960de41be83cf1c4e20d4415884910b108ae2b6822a90930b8c16d88491c4a214241ac099106a20ac1758858906b20d41f88b9d97462e4c5ce822904c22e7c6328b8e906b208c17588349c530ad45ce456b90920b7c18882b9055221421a4c56b0691389e1e784d906f2136c7134d078632341a713ce231081313e1898c4f0689389618c82f09c4707542804e2197d231640434e1f99fe31645584e1d838e0fcc6538d969c37123c7004e19880e38526e2c5231ace2aa41fe8dc48a77075429d8d4c9b8714dc6e14e17840a146a70ac5331acd32461fe8c909c27102c24b85089a8314a460c457d89da03bc2be8cac855b07141564d0d83be350261cc0f91a19163e0ec8c388997132c2c74e119042200c0f88738855b07341564e0f97e61dd2706c3ad098d1f2e194832b064e1f2a1c3c3870481382e2e585be9c1307ac5584e07805230da702c209037d157e2af833e87630ec41b14a0d85da0bac5064e03860e0be415e4e0183b61422556caad067d32c61948cb09bff0ca40f68c129bfb0524155403b8076014a6fdc3230a11226613c821b045e0d8a156c1d11131010615680409bd305246f44d0b80ee342a6fcc4091035362e0e38d8a9bef2eec14b437b86f60dfc0b04df585ca0b744e54df383da161a52bc2e505ba295a6f8c1db19ba14226b7c053017d051e0a381bb029235ba6f7c4910c8d37b60a2820102e501060a380409bd707ac1064de989120aaa501c2ed05ba0bac5014d1783ae345a6f3c1a50a4137964dd88970a1e1bc26f1c5570a1d37861c182388d8f07140e181c70d8d157e2af80869afb34442904c1589e2051460a4b2b965603846be4b2b965603746be49ff85da0b9417589fe9bbf079c5e147c185da1f022c3c1c70b0e35623e0c2e50f81377617682e513a1295616e848185da0b9452a400d85ba0bb44ec4007800e003223cc48108f12f0e2878bc31b2d0536103814c9acf0c6c6b347d383da07ac3e9440580660fd42024cc583e62ac21c0c381082d17a621081cd0bd1004e17e8cc500252f265e484fc82db0de41ef403d82da00f26a0c40d091614020a6c07709e22f1c6a0403d807a11ac0a64ddb80e201cc34d4dd981be2d6a6ebc3391899375625b80689b8707540d049638416370c0cb896294f70a144f54469875a11a2510c5e51a09128e0fe80cd03ee0cc42518174943f22ac51088d107ea29ea455ca1f07e222aa50fca1f11992a6e0ef8a9a9ba7077c23f85029ba3077c0df4dcf870a104a6bcc20709e201dc5e38d7917b137362578c4c9b9712c42904d7987fe35e26e4c35906be10ca2e6c3d50b99371e67f85cb195d16b625b84e683430c6c2d640c58342050c0624dc18bde37046604dc58bc236f618f8dbc9b8706340c989dc9b83107c0914cc587de33126dfc1d50a0536f62058d5789160ac25dec2011aad141e18f85070a060ff42058bbc9b070e8c1b14d67891a0ac265cc5231acd15de0ff8d82880b32e42bb8404823714ac6b340c582ea031408d447588ea33fa689c14b09020aaa641c44309f911d62ae85ed08e912460f78ab088fb12b41ed401f803e320a23cc49106c50d2623e834908f1040e0e18102885f10bc6894dbb8002014a6dcc1db1b2214226dbcc1f017d36d60b1801b02c136ce19881f7010d206e0ed849b0636142215dc235009e0aea405c80b12e6061440d4db185fe02226d7c0e1168d36b62f18c6e943f0fdc50f4dab849a09ea6d4c0f7006130ee154822d0575017e02f8c3a81770e0420a4049809202ec0b24d1983b2346205fc15f1b2602fa6d3c385082936960a284930906034a62bc4f518ad368e1548319045a0ae26d0c37907b2367e1aa84149b3b017c02c80109b3717ac2a6807e8b8f13cc2e34ced83b6123c6764bf186322fc2528c2e914a13666247852319a9350618f850707fa35e2190c32103b235026cbc1c3041935860ff8d60809b125418e804c9b2b2ec40434cbb840232ea6c9c15f0712058a067c1ff019d342e0a28d0a809b01345db4d9182c20e146974d8f863e101c28441058aee04126c6c38507bd362e0f6820c9b130ce40444d87896205da6c2c3d109d1161e2c3820c85270c641494d838672018c0444d818a9a17d26bfc1f303ea1f4a6becb2501c62cf26bdc42b0a3535e62778aa9183a0cec1d3821e90b7216c40d819913b910d61d584349aef0e941ec44a38942128a6bac2af0952120c6984d7382e234525d7c1f706622ebc6604d71828a05ca6aecd5d168d11ce0e8807f0aba11ca6b7c221061d07c619781f7175e07c20a9c153037d35b62f5854d17d135ae0a28d69896205d2067c05f019d359e2588aa89acb0cb46564d6384062ee26b0c4b700c605da6afc28909f9357659a80df16c9202e0ca81831015356e08f81749ab3) (ReplayFast.packedGroup 6 0x6f6199834483770cac0f7855e825b04b410e821b03762d241328b4a837709ac1308b50836b382c28741359ada33d2096c6570436087413b40e583a2155c2f28d5f010103862388d3e81b7037411440cb869a0d5420b40c9805e154a04fc1cf07e613f2023c29f13d100b614e82a11429005e00b8aa2804b12cc1654017804a005c04f8c8f1555009600b83bf0716036c27a84f301420394012839f150e2abc14484430491009600b812d04f6005c0728c93013e007c1c5821b09ea0c2c0de830305f60284065846915322a1c5538bf7051213540708836802f005c01280c91541009600b8aa1026a00941318aaa804b009410e8aa301b6027c27a84f301422a9c5578a9d07520d8c1c48ab309a22a1c223836704da162c2e183b907222a6401685e6804b2a8c06d8aa7153a2a1c136858d0b46110c1b44017954613d42788017004a0e7c22a8432804b091c0128285050e04d41318ac0804b005c1238135004a011c0dd8ae3036a2b441b880db073a165455f858b0495011e01281350486036c1128025026a06ec2238aaa804b005c22b8025087e036c5728abb008e0b4a012c43f002e115c1238025158d097e1c7836b179d0096012825e802f005c557422584f227aa0ddc4f509de373a00bc13504c604d41238017048e04d412180db044a0a140dd42278b460a92112c247026a090c06d8ac1050e06ee13c89e8802f13d427980a106fe005c1b18663050a0a1c0dd84f509de104c560401786fe036c27a84f309de0e941c2841307322b4c1ce85950b162b0400b8287044a27a411383c705660dcc24e8ae687330a142218a14870b0dfc06d84f509e6028421f8249050a0a1c0ddc1bb1581091e09a84f509de0e6c56b837f048e2b64209845915c1091e1cd8ad715aa13d42788247087e110c6338ada849328544f48663078a0d8a123c39b15ae0dfc56a80db158a091c2cb85a30709091e01284f509e613c41ce8249048e30f4567838d07320b1456d8c2d15ba10cc32b83d109850e6e56a813501b62b1416985970b46098c56c8447070b2af41b4c2890549098e27a84ef04c50b4e0128bb484c70e14087841a8497005c2b541bb88b22b0a0dac4f509e2047c21a416993f610844fa413586160bec14a40db81b62a841328aa2825b2fb4072c09f06160bec647829881b70324553827115450326050837f0191032e27a84f3043a0ec204fc0e5013e03ac55340c989ea13cc10e8d82813f2a4c04f8a99153a03240118a8a81930324550839101b613cc2788c230b8210ec1cd80cb156e05a41e740c981b6308c1b58263004e176455b839109e2170421d85930192032c125811702d20b14169812c813f027c54c83bf01b609a42b98ab7074e04b655785991515027e1df838d0716086c27a830b037a0c0c0da82fb0376028454c8aa1013e11a41d48175156e2abc266816b088204b44c4813501862a3a096cab70766036c2788ab309ca0da423189a10c7a268c1dd812d0b8623a421185bc8ad70a2c113444189ea13bc21f84411556043c6d343cf875a0b2426343bf89ea13cc050821b07160d8a1dec29f07e20c221bbc39107790d9618c83bf05810d262108c0885b707f46be417d87ba05f41d083da85ab076c18a8cb48527075c5dc80f5086d09665af826516b108ae5568b468317097426d818b09b615b20c5c26516bd02c60c582d506fa0de41bf836509b2136c264822b04b22dcc59a8019056a05441a480b084b3136c1be8b4e84572dac1f983f1166a2dcc5a782b506ee0064115418b82fa0f3c1be837f079a0e8426d8b4f04c2096459a84b701ba2d1c5ac802d01b105f616a8293079e0de41bf83cd09b605f40c589b11026334c54f8d0d1b7a1b9c49b8889134e02ac01983f516f1062e0be82d5079e0df41bc83cd09b2136c0c5882d1ace34346de88270fca0b6c411418b89b613641e6837906fa0f3c16a817d031615ac54f8195105915ae4a48d671a1a36f44a2887312820b6e1fa88a082fb0b5414983cf06f20dfc1e684db0ad626a416d817d0ff60604496417d85b60f341e7829313521bdc0be88048def0f34149818b13510b6e16a84db079a0dfc1bc83cf052615ac4d484a1096e12c437b82db031620ba16dc4a109b60f341bf8379079e0b54149856b135212dc25886f705b6062c41442db879a0a4c4d484a105b51bde4a582db128d15ae2b586f712d6061440946f79026051405c888907e620d40b88b8e8ad7060c0ca84a1100a12dc258882905b620ba178c1c71a750b6e0f6832d1756362a16ac293079e0f2c1e682d5105606544d642d589b20f2c1be83cf05260b540ca82f085ab207416a8851096e060c40642d585aa0b6c2b5885885e320740c28975096e0b7c4eb429386fa0de41e583cd09b2136c17882931c4604dc37b8a09114e04bc4818093052e32fc37c840513d91bde711809905d60b7c53684b7030a267a149c37d09b2136c1498b4f056a2dca149cb93113a0df41bc83cb079a136426d8137052623044fe8c4f05d6296a149c1371c46341c1498099143d0a4e50e8a0b169e1bdc149826b14f51bde19f85b30aae2fa417580930ded282e194832705d6282c2578a0084b30964556c0dd166909665a38b4f04b209845ac4a1d860e0be415c48c191820fdc50e48ab86220ae4452c2ff068922867148ba2913b0de426d8b6b09b6))) (q (q (ReplayFast.packedGroup 6 0x29e103807709e20d641a98361014e1634052c18d0c45002e33d864103da372405180a50b7a108430e8129125a186c3098d970306002c2bf45bd928a190433d809503da19ac19485110bea17dc2db854f19e2362c6cb865f0cee16f430d49458cf619040f6820f0c0124de2468da2925b028c0528d088017002c31b41b383660c1428248e9806633442874035805e00d20eec0a501420772460c1e71c39229e05180a71ad1228605180a11ab920d605180a11069227605180a108be2caa444c4f104022f1a439c1d7182907760ee8114802713bc1088012863b11e418e8045176d216618f8508909f32846638518908b14fc0de457d8a6a300205bc0b70af920de24a84e285570c6c24685331c2a100c1fc850309be069c1e182ab06c5062e271818b09d115ee0f08dfa80db000c000806c86ff0e7c1bf80eb0af520be0f58e1c904f0cdc2578523040a147228dc1c71a710be629182f9091a146a30fc407052d17a60fa85e88217005c08543cf8a72187a016c3cf0059039e00b80e68c8b01dc6b145bd83be19120d8c5250361113e05385bc82db113c0b641f983f22fd2411c31f1c2516662968598843f1004687419d89de087a062c19d018915b60fe856c828f06e40a3481d821e37da409c1cf1a8920360ef8d788ad714ac2b54801866e301407c84b88ff70cdc25c851c8fcb07540fd839c8bc3052c237439d8a5217841ce46518a460682326c1fb0a5e3332089c527022502be2778dd0806b005401a80ae8c8b029405086448c8f0ca45ea420f838a34ea009c20f00262f1a002c2d50009191620881148c7710845d74621832e188231ac629041918c62968ccc8c5b362c314cc510b01189e07081608c43060c31d46118a7e2ae2307c55719fd182e1958c1688ef01dc23b46098bde17e6194851088ef13c41038bc681070c8c04143ed81de30920b9c51108860cfa028c52d0605003e1ea84e4801707f46e04005812a026400286350bf1001604a809901220fb4007800500a2002c23b818d0c9a19143088be9062215545d881730a5a34fc328847103ee2edc70f864682e7127c0b986470b322ac40fb8650893f0c440de44778016189c310860f0c5a0c445f485551762382431480e1176d0fb6005849f0a5a11dc1f686210c1e18b431885fd83d60cc471043ed9b8e0fb223bc5f90bfa182430584771be5127e007800500a2188c005849f08ee0fb224fc35306c2002c159849f1719002e04a800b000a003c02887e50ff602640c686448ff70b6429a8099062a0d14199818d0c8d18d60c685fc8c3f0c5455c8407195105ce6f786348017200404a80a3014e002c25b81751ac205cc307400b8c3e002c0ea87fa82e714d404a81a503ca05cc2aa8bb1101a166467b86309003200431382d90c5105ce2fc84ef014a029c0b981bf175218840fc880d8016187a402cc070ac12006002800f19ae01443f2c535062a123445282bc80a70cdc6e6400b801e014c00587e500ce023c3fdc17f030618823f2c00f000a014c0288173014a029c56581bf02fe060c107862082e7003c005807702e6019c002807500a601445644173836601dc051800b001e029c0b94053800a003c05380a102c2057c24a80528f13151c5ec46f989b60f6237bc32b0662290a0b9c1731baa05d21f6c62d031a193217cc4ad094e127470a41b187f206c428282f506022f640d483ec836306940d88bd905f20fb2331c55317fd12f625e85c2819b03345fa465783d22f0a31ec557175103e607c8c908be30fdc2ec45e799fa15fa2f0c0570a3912e625e84b906c517660e38ca70419012e0f083230095107615e841d0571170e19b851887030c8c6698cd50b420e02089c335062a147402b85048217042c08981be8b7b0e84235836286af140c17a82fd0a3a2f1c26840d386aa05141ab834d01a516860ef8dd31a1a2f641ff836280af0e9c5ec83e300ad16662588be08b2f0f8c1d483628a37068470a81a7034a302c28d842b093916560e38dea8987131460a84c2825b04b46e242db825a0b6a2c6c12d1a2d162e0968df08afb04b46924479825a11e22b9c12d1b39141e09685068adb04b46d2442f825a10ba2b5c12d1529154e0968d1089a304b42f040d3825a034a25ac12d0969016e096805a899704b4673449d825a337a1fdc12d07f511a60968cdc808b04b40224459825a30b202bc12d00ad0d8e0968362802304b40084447866e12bc28c42d384ce17c416940e78036039a220c78907e61e2a00cc019099510d651d890d084228d20b4c16911f910ce0db81a902bd104e1ee83a101620f6a202c4050326063440f44058ff2065c40043c5878a211c16e8844878b0b9416c884e84ab37d41e2404780060952016c02d008e27aa1e7c283053a011c4fa43c5939a0b644ea43bf97622e9a1ddc3350a310ee60fc8c8c87630ca4656434983ea0d221cec52918050e6e29b8a9e873307dc558439183ea15f21c7c1cd00fd0e265e48cc0870b07ac6cb437383b632ca1b8c1cd08090dae0e38d0486d328842c043678416026a185cde30b650c0e1038ccc854b07cc70f4287891e14dc66a426d881232da131c1df08121402130c1df1939092e07785a081070784041424983a632aa123c31f19d9058e0ed8162848705141008d868453071c6944225840235aa10ec315066a149c1a2421b862a) (ReplayFast.packedGroup 6 0x16846e1868a8b2708fc2c586030aba33fc172860705d6164c33384950c49185e344862b0cca1a04309c4951b45181e303860d827e1812303c58b065208fc10c821719c216cc67886708c0b190c11f86030aba2ea2124c4950491180e11f858b00e2086410b84ed06520bca300c25b0521154623b84e10796344c050414b8296154228cc4ef19da2a7c0ed848f05ee0bd420183f906ae0d640d7846f0a3210ac0d645ff8556100c1fc85fb896612a405045f785ca162a204c23f00e210222ebc0cb18b9175610084bb0a4106ce1578d30833b13c428281b3034a067418783e517b1173e21481b0847f08fc2c545978672165a2d4c31b091a33b420e423f8c0608fc17286668b430b9416e867e8b3f0b74334438183c2148c223842f03ba0f8c1c0423f8b4208fc2d48dc31a32167a2dec22d052b287414a459f8b3e190a2d4c5a905ba1a2a2d4c04d0c5e024c0c6864e8b430bb433a458385ca0bb4341456d85ca0b74343864d0cfd08fe2c184eb00e60cac11f8561174e15b22cfc18d0c49166e21584bc8b2f016c04445938cc2199c6d186548b1b1a2c326864e8b17025c3364583811618522b9c5370a46194a2b7c42b088d159e18d85668adb024c3214565810600745488241070615ea298c27f0141143624d8bc4894b14d454d423d862214e41a282ff091a3854455823d05790f262aa807e812f025c0488614876718f42c0439f828a35821cec22d1a7e11c450e8c1a871b11c427e83ef1a41025e04b821d063b0c7433e43258a9e0e1218ec33103ee13b41e44097873a0e7c18e8679012e0c441a28335064a13ac1e481eb0719025e04b866909d601cc10c8217065e0b6434382e10b4e0f24341855503de1664286409789d60c5c04b8345064a0cd432981eb07910e7e19881f70cf213ac1e4439d863a0ccc1a28317093e0b1433c839f094a0e7433a81890765129627580730432085c2d38555094a2fa430244a589d6086410b85a70aaa2fa41748606873f19e427580730432085c252839d0b4e0bcc2aa85651b660e7a286cbe90bf5129618e8c190c9a190c0c18638879301cc10c821705e61594043431d8cf20f241ce80990792129428680950c1a01cc18e450d894a02542ff44a589d601cc204c219042e169c2aa8be8879314b41e481970ce90f262988642876719a460c8638873f2fa4306439d866219f21c6c0990ca50dd61f88cf4863b13ac10c821705e6153c6c54309866a14b41a242b583b6123c6a842b385da27120b1c14502c50916204852519a508fe10b82190b5107ee0e8830882d70f4413e415182fe060c49e402783f6075418f839c8037007c24a8bba8033137400c8b1700320ecc1d083a5071a132458c8b0d004e0b1c231816b0b36314a00cc3b309ba15b41e383a1074a0d341c684c9048a006c5a28185164a2d0c0a882c708c60dd400c84a5166e175c00e85cf047e11ea00dc39f074a091400d8b40848b0ecc26e856d073e0e34264802701ba09140b582b300360c745b642b3804e0c74598401b8792006a122c56d01ba0f241d0839f069a2ccc5b782451a5908fe15982b5047e2cda00dc01b048a32121d9c3a3074a15b41d983c9073e2d5c59c80dd164e33ec5aa844316a10ece1d18b10848b08441e383c3025209142918168848b15b41e383a5073e0e8c1c684c9076615bc2b9858b0b1a07b4106857f0b02160c2f785e50a96165c19e88fd03da10846b2850d089a27e46828d590546118c2cf85930baa091425280c7172d165e0f6820d0afe17bc2cb89f302e716142db857f0bde07b419481730bb1165e48183b1140d16360e389f88b1715bc2b983c702522f044fc81ed041a16042f28129078e027c44f4573878e26a22b7c3c713520f1c4fc83c707420e7c2b783bb13f515be1e389fb078e27cc1d0839f1a2a0f1c3cd81eb0a362e9a1ddc52d077515b61e483c7104915ae1f885d8863b0b1c6308c52800b001418e42ab800a0aaa17cc00505f10e76002839c8acf00143f24553800a1fea283c005100113460028662899700142cb44b9800a12e202bc00500ad12d600285a0870300141c04113800a044a069c00501a504b6002812c85b7001416d449d800a162a23cc005113111de002847888d300142b9442f800a141a1fdc0050ad90d8e002842e86c300142b5435f800a154a0cec00503390d6600284d086a7001425a405b800a016a0eec005099506b6002849c820300141fd40a7800a11a2022c0050089028e002856e814300141b14011800a0042009cd550135002e2578d14800b001409e8617000a002c22e845b1141002e00580050146004c053845f1731004e005800501421154581801316cd029e00580a181460284052cb2d16c2037c59f400b800a2274002800b16e21154450400b814602840058b9116fe004e00281310149002e00281390c360404579400586be0d641a98005025e04dc21b866f0026029c0058b71082a20d42218b5e814f001409d8616814b046430e401384220012005c00503aa004a002c66f0c820014052861303d6083c30086770bb20d841f781dc800b002c0528005013601d40f08889030618da002c35f06b20d4c0028527014e10dc09583d91142065c30c40a7800a159c0d688890c41029600580a708ee076c05240a78cee002c10380a706c2079c31b8197114e19ca1b0ce1d0c35)) (q (ReplayFast.packedGroup 6 0x3c6195878e80e3060c4414057884a015c03880f11436168450c40f180e2241c038842500ae07a407888a91432192c70e8615142903c60388057067201dc0c682e5032e25345078a1703ae0aa409c84af0606002c24a82cb075203c462e8603026613942ee82be8cd3293c33688b88847070c694407180ae109404580710cd2108c38585a10e19108e0f4818d084619c419f832912b60e7c0c1898e8ce30714608466383062632038c0710cc621a448a81b50d95198e0f481970b521854005841f0cc6195c385866f9c3a1c1a331c8b9025a22d22d4c8b7149606d438440718b5201c40c188e28b5316a430a800b083e0ecc385812d0e0d0ece0e283b30cbf07a410645a9827216a231fc195032e04cc41f45a9867a15240cb8a45183a197c525426184c2160c09c82e514c109865418261063616a2212c08b084918760f48d96884b109402b861d120e18fc50d866d115118fe0f4863e8c3b109402b861d0cd2198c35f870d0cdb070c6ff46638cae198c45d466b916a0d2445d461d884a015c30e86690c7f04e431f46698d96245c331c329067e18f42d9463f841e1c1c1a4870c8847065c526832908451096045860d00ae109428bc1971225109630681e9032e083c3844423832e145c38440578116198c15984c911da26d431f86e9138e199c4e4832903ea3024451833f05ca108c21285b30aae179467f8c6f19ea0dbc23180568ccf074430a89c31ada3412331c8ed0566198c332c5ff0cb5198e159860d13860d244e4466183b61264280444b87ea112a2ffc5ff1c29197e20f812c8cbb25b40bf89388cb70b944de465985da1bc232ac8d707e22362329c8ed1392193e21089c28c97065c50b46499aea124c050464385420d22320c2ed05ca212a31cc3371779009617b82f5004905e617b860517ce0b2a032c0d100ca05e2137c26f169518de2b785cf0141014e23b80528c670bb44f3462f853e0d22315cc49183d189e6c08cb08c4b0eb41d0827a8c470aa4165802b1899014e257852b09be0f44029462183da079c3c6416f82de082230ec1ed03d2245a282ca3112161414515461b863e127230cc3630a0d03860708da28b870cdc2918cba80a70aa419b84af00a614ac2e18bbf0595174e6eb84b30ba5185629583028c1b148c181450983be0f1c26e840d0a11145e0e2821681e313c428b80f5037e03c462541518c2a054430689768c2b054430a461780ca01740084615832e0634499460d832624aa25ac81f0312200a254c323096612a425a4607867a36cc2b085e51ab211c427284e307a21512302c2f7190d05460c481508c0706dc6404401881e100405045f79b5e2d922edc48f178916ae0aa80ae82a7005c0a944d7878e0f3405044a98952135c2d545d3855211dc2fd8233173916ae206857a855f0abc23745a985da0b9453245a785da0b9451645a1838e37fa2cfc24f04ed164e1728a588b230b94529458d94aa2944535458b83060634498458383be06820d8c42d0362332417a8a97095a129c2b981ad1aad15ce1ac8e168adb148c60e8aa91b7a14422a9c5231a1a30745548511894e0d8a206c40d07fe0282282c32904310d6e2478d0286a3070410c418b86a20d6a0bec4e3031605f4274438d871a06dc14944fb86561eba276c33f0b2216fa265c107021a06fa261c4dd02c912f61e984e08947065c0c6895c869707b40f3899a80af11ec2e98056861707ac185405780ae0d2a24bc0f308d112160f581e90ed5110e189830882d708b40b54409832a06343fe43e385da28da1c6c5c709850c760e583bc8617079c3c242f9871a13ea179cda9002108fe1dc8e0703f102ce0eb80b3028a189a10cc1ed175a32b20b9c17317e5085e0f48c12842b0514251421382e6362a0d5c30b19e1063e2b08db2825b071c2ed405780ae13b433a407180c60a4202bc4430cfa06ac0968679031e015c288805300c601c432182290c7104b602b8213042a148c6b382f9063604b460e8aa9101a0f8c20b83830c022e6a0cec1c51a5102062aa85b10bc602046af833e831f16042ab823f1752063c2c0855700e2162c11f807d05ba192402982a90b522fa4327418f8b02155c02b823f031e0c0c2918be9033906ae2fb8666833b17dc342418f8b42162a02bc0570c2902160d980a080e3015c047861480af015c275808480af08fc038858b0656085c10c82f30aba0c7402b840917520b74176858d0d19021633c80578a2215b4154831b010a063c19b849719d606ac281848500ae170c25e819c80af015c26582ca83570cdc0d281ab0a0a33942a94497866e0aa418d84ef05622f6424b81a50356154c6718504831f15b4042858b0656110c2b9868f047e110c2dc863303920c6c03882130432085c03f85550b4e2b7c566818f056e36fc3294573847e110c2b685b90c6607246e18653012f07ac69d40858ae6082c042823f00fa025c04d4573888615cc276864b0a521a3a2b6c085047e01f404b809b0886162c2b685828a23167c2c544ed85da162a221c58b05da19d4221823f0c0615740cd807e8887162c11f8219042e13b4038832905d60b943028ce10b660cfc2d585eb0be6144430685930cb2196c6e1844319ea19722c9c60d0c0e086410b858b047e33842f983290a2213b403882e50c06157467f85b305ba181419f85ab0bd6185c2218cf50b26) (ReplayFast.packedGroup 6 0x15be35087df06ea1f622b3c3ab1a7914660e5869689670fc41fa875a8377003c0dd85191b8612ca28ec1371169146600781bb027e0a7c284c2ed148914160498706837706ec007813f01261414194833f0b66155c09b85190a11141609b89170a0a292228cc5b30aae0d24383850f11691426365850f10d114163868371117506ee19b800f0ace06ec259c29f027e1a020ddc4b3001e0cdc2b38d410c9a0b9417687c10376264a259c08f001d055e18c85bc82a7055c0a9440d8a7e36121dac1eb0c4106c629181b086af148c28c43038a5615ba0a5c4ab029503360fe80cc81a707f4069429d8a460d5a12fc26704bd07060cb818312fd00b60f481eb0ee1004e0f481eb0edd003e009800f05d627a2009c30300260a7400788fd005a07044fc844d076907060e08013053a003c01685ff05ca27ba1dac139113d07061818013053a003c02bc19713ed003e0e080570606241c50c82ed142e31cc0c18d5912f611c425b800f032a20c20e0c0570b520c0c48387a50cf6070450a83d10a6612cc136c18d12990706195819b0b86286c10c81c303820654454894d06b620c20eec5250b9e18fa02bc40d060616a4009805704da14141e8851d0b06195c0ee866b009a0ed40c1818d0a1224ba1dac917089a0ed232bc183131a12dc5fb8607831a25622c1c56505ca242c2268139115d15961728a2e8a3b0f44257852b09cd141614f8505148d142625b86068a0b0a7c0ee87070d0212a6026818d12a909b614f87670f6e1ecc226826c881b004c18180570cca0bb45258913089a19da0eec0e50ac22e9a02bc67b00260a7c2d4830300ae10342ff83d103ba317a206c7b312221474383840d0cf222d2206c323095214140e089551a3235d470d83730aca10342848cd88a0b060c17289890a0a0aa4246858302961424272451d831a195c0c18955116a26240ca867480af0a7c19b84af0a4614740d2865100ae1a061728a2a8cf719ec33fc2ed122519ee18180130b52199409c867a8cfb065c45b467b85da1ed445b86798c3a0efc2bf466985da293232fc1970e1118fe0ed8517014e0bdc2808403035a12e469845a98b520c0c31f82e5141e0aa4674819a8c7f16a432583028b5319a400983030b52022c14f865f0cf20a7c32f86150c7e03942c082291b1619b41cf898e8c7f245432b863e8cbf1c1c4888a47038a03942c0865e8b53022c33485a9060519e6385866b8d96113409c86be8b53065c2d4463f827222e22d4c63f0b5119a633480130606022c14f866b0bfe14cc1e884b3031a19c6172894e8cdb06344ad466b8e0e0ecc488466980260c0c04586650b4e0bb438489130cae063445b8df912ad19960cb8ba48c6f0bb44f043038606004c31b89b504c203c43c788ed03e6271c3328d950bc519962df86708c6f022c0098261060626d44e386e9036a19c20eec1dd0aca33622d0c50f1119145e0ed80a70a050c0e1818665056513b60bf896c8967123c6ba8a9f09be12cc0d6444b853e270a181c01304c3270c14f89b480af0f4426f848b0605014e287889a8027015c02980130c6e098422587650eea1dcc19484ed0e8e0654099873284c318dc00982610a2e16840c688da8b4307ac195833f0b622ec460b85bb0a9e16846cb88688b43238c1ad81950fe5145e31b80130a2d098600980570ecd004e31b8053002609841948349067e16ec2a7861d032a168433585a1027219a2335c8d50266217a136c1390e9d0986009863700a6015c130826d06560cfc2dd854f0c3a0ed609c88ba84db1f7c3d5844d02721d72130c26106560cfc2dd854f0c3a06543358bf302662192130c1e90fbe1eac2b587d8802718dc1da805300ae0cf4336832b067e16c42dd8bb10a9e305c30e8195031a098433c8013013609b443a4679869226244aa8349116a19d61ad883c84c318dc02b8053076a19b4195833f0b76153c0c6861d0b66155c2648675087e14cc33c826110f919e630e8d531aaa2ea436446758c6e015c02983b50cda0cac19f85b1176216ec2a7818d032a187460b895b0cd6210c1ad898e8cdb1ee41948349067e16cc2dd85570a9e18740c687b30cda1d245d4826d0d2d19b66a98d5517521a4a31bc6370cda015c0298799067e19ce67e85b0876b0ed43398329067e16ec2a7861d0cea065c33bc139116d19d61a48197148919ce1da8053032e2932338c139111919b602989c88c6f015c3c7455f877e16c20cdc18312f5014e0cd8053089707ac195855e884b065c4ab405380ae1e9402b87670336015c212844b0c6e14ac223856f0852014c1224637889604e42f8844d032e1f6a2f8c1970eb111360f485f088971ecc0f4856b0f6d10960cd8057067a10942258525089a15bc0ee809a88970cdc1de85c3177a107c30181970eb21874695844a8c07065c3ea444d832e156c3ac81c3042d10960cd8057077a170c0ca819702661d021dec1830f05091617287ac8337015c12283b511d623e43b0832b067e13b42d88867176204e419588f911ea0ef40cd8086876b015c078833f0b622ec43c782bf83e6021a122c33700ae091415f8c19177a149420f89b501e20cfc2da854b1386112c4464245866e0cf402b8245057e2ef42e180f1067e16d42a5841f026627144e1844d076a2052122c24501350c0e23f8636857f015c078833f0b622ec44b68c170f1d)))) (q (q (q (ReplayFast.packedGroup 6 0x155c65882e509420bb45d4871d05561c3a072c0e5082e0bb419e819505d607042508cb10be617940fd41c1819a070220bc86b124206d436640e586520ce42c085850aae16dc19f84170a1e039446444178d82113438f43398c3a22c2092c19b0066003c09282dd065204e420b808b1a320d6c2d88bb10bde16441d881290671105e19484170b0a16dc225ccf11469105e20b829f069204a4472819d0d99105e4cb819d0e35049620b819b0066003c16e812486b70ca4225412582720bb42348195092e04941ad891e88d30514194819508d217d42db8cf10b22214424d8c9e892f04a43fa446987620654428819706b629ba225ccf10b21105e0cd833d0066082c09c8545001e0b7420b4423892e30fa20bc3e51b1628e21f2c3290afe16142f785b7196233c42508c71106e16420e0c853078a0704414419b8066003c0b1c2dd031a2542040c48f02c500ce00780810066024c0cd403387ca0204019800f0116105c16e83290f2619cc678441785ba275a1f2c09301010ce64728c170ed509b62df88c4810300cc007808104da066a18ec48f017236d41a98469191909b6007808f05ba1f2c5398721035604dc46540818066003c04082dd0652275c376829f069206ac47881291121020616e80810e360a7c1a4812f0d990206047812f0652020414f8cf1069216c467e876a81030ca43e3826d14e233f4040426d98e2370c2c841fb916216fc51c40338066003c049806585ba26fa019c2dd001e00cc032419f85ba00ca0cdc2dd13b5019619e813f01350176273817702ea0f4c1e18d3c8067023c4df400f8066067c18e800f03f6066c1368049896e07f403a81d901a605146ba8c8900ca315c050805d07f6364c024801102c203dc0a941fb863a00cc325419f801e19d42bb831d0cee067c01981fb0672209c0c18980867315dc0948a1507ca079c4bd41fb863a19d400782031b1219dc0cf80330252105c19c81fa882f07b450a83e594323874454431d8a0a00cc4da428d8c1e17ca0e0c3d117ed067e33a8577006614140e089b4825b14dc1b9407187ea067a029c3f513c500ce019812d001e15dc045805300e2183409481830be221fa038c053025a022c2bb831d0cfa065c4c58ddf0e11014e096808f056604b4045808f006618344e386670dd100ce09685770cee00cc029829f03062622029c00f025a19dc019812900e2022c1018d890aee014c1468583067313bc19c807705520c6c246830f083a0ae470d838307ca105a146c55f051a1b9439688c10e5d0a3628781b50aae26942c0842280a7022c2bb832903da0cfc2d985bb0aae153c5d481831b2e1aea019c677025a023c225800f025a19dc094808b011e12a44f286f31136014c1fa81ab00660a342ac44a9801e04b4094808b011e0ca419f85b30aae12a428786e88953023c44640718cee04b4007808b011e15dc254831d00e20a7c1768183134112a609484a9053e18da2f8c98d036a1b722c1c18305ca26522afc183110d01c6038855f032e060c4d1455f86520bb419f85b30aae143c2adc1830dc501c60cb807089530bb431986471bc9067e0e18bc3033e04121dec1ed1b2d09860fe8c30825b12a409682610779152e0e1874e825b0984007854b0ab6157c098866b1856107c3d9829f0b861ecc09687b68abf098431f455b8a96098428286770cad152e130800f0b6616ec2f2854f0952156c1b581950abe12dc2c181290b86152c6cb81ed02561d122a5c731019a152a2c1c12b0e85157e25485bb0a9e0654130800f025217c46cb81ed032e157c3ee8741098203322adc4a90b6617941308675001e160c25b855b064604a4098818d0ef6123c0a285b5819a36e22adc4b70ab616fc0c6877f032a03343a145838952098400781310c05157e0cb818d0ef9156e09481310ead152e0c6874889530984282878e84c31414195867704c212a467889890306270a254c2610656003c2d885bb1762153c60b84a9070a04a443f44a984c20cac2d88bb1182e14144b6431d8252003a130c677065619d4130831d05ca33c42c184a914550c762af82618cee0cac282867b063a141433b82610b8619cc4e442618656156c00785b119fa16d42a5812904c2272444689c30c720fd45ee431d8cee19d428286790cb60cac02689c3138e0c7449c467b99e2270a33cc6770a0a160c2d985e5001e04a44e189c7013e223233bc131001d19d62828c5e8cd715bc332ccf10f65195e3cb80f119e10efe5d483bf0aa9014e02986f2880b10142cec1911885160e195855b99e2142228ec2ed0e1102060e880808a0b04bc00742bf87ea1caa0ddc3f71509041628780330209003e28281bb001e0afc3268a1a8a0b06ec48381bb001e141404787a48a0b160c0dd863b14290afe0dd82ed142d07ee1728a0e83770afc0dd858303f60a7c0078a47036a1412012c24d00490afe2c181fb053e1474007428d8b3a0a320fdc1fb057e003c047876683f7003c049800f03f6193415f85830376023c2ad833f0adf0ca43dc455b8b6617942b783490f6507ee00780930376160c00782bf011e195c17687db0d3a0fc42ad81fa8caf0bb43ea42bf857e160c0dd800f06560cfc2d985e5122224541ba80930d950afe195833f0b622ec415f463f85da1ed2310c2eb0ec516f617587a28b530bac3cd4583827e003a28cc1d10a31) (ReplayFast.packedGroup 6 0x67e15a813b119e06643f540098f620b6c0498009066e009c09780cb87ce284a004c30f00120b6c29485b90126032c18f8ced04da085c1af40cb85b614a4187819f147e33b41cd82f5019604bc62e8c02833f0c3c16d85290b72024c26481ff04d9002618781db028a0b6c0498d410276090c0cf812f1bda0ee463e8009000235ba187c06312a6270409d819110750b6e03189c083ff04bc1b58a12823b018c04989c080c728f4459806307fd042e24d8da280e3060c4be406386ce01c4509831f00c6042c0ff807704160b5c0ed81450726315c20584170525042e0ff80770676042c0ed8145182a315c110840b023a0b6a110c31f1c02186c24c843105b5042e2b6896280c70d9c08580630d86243c0f48d970b02155c2bb8ba90659018e1b3833b00e2284c18f81ff00ee13bc21681db028a305468d830f08460a4403180590442206c41183fd0646028468a83ab02e910b665c896286cf042c1b3439383b6386c3c4432d8e520e4c196871888472ff42ea4417891e05141a985b487271ca410c86ce83670e4c1fe840b0c3212e424381b287270c7c7008c390c36126421885068703102c24e4355840a148c6de8355085e069c1c0836301f202821c0c52308fe302a1aac355086215ca1afca330922261a191c3fd08160d7a085c3931165040e205861a80e301c446681c302061c8c28785570b02042c694899c821701c414988cd02061c8c1418381064629f40f680770a1e15542f784ef03fe06344b081db091e05146858081073e36d40858a69183e0cb464c8c8c864732e41914381919a1c8c287855517621f340f58ab114d20e046d98a7c8703170c191410380e2040c04587cc820701c4081832383062672081c29300e20e0453e81e106462334211848f1c36051420b83ef02c2248c05480ef0c3a33cc0814423831a25821c0c1e10506148c3288cd314b6032c1c082d914d101c603888b2882f051424782151b7101c6038839381161ec41c987d31b2e15fc5d886f7010d0e4e149839307ff060c4c343e786d61c121c9c2b505af06344a9407180e21c12149c197147d033629980cc84db1c9438882d70e310776292859b03b901be2e7852504da01bc25f8292834713fc6c840c5818a068a1c4c2011b950dde1008bf5191a159c290436b91660dc4487435b88420e22089c1db02250ce618882bc864f0714198821886370db41bb801507250c2e13e83a304ed0a7e2968cce853b12bc1dd40e595520394262426d8a4a173c28b834d04d90a4e25d835f035a1982136c42b09a1098e2588d15044a0eac0a28077040213c4149403385ba00cc0078a108217206c24d83e702c2042c5f542438636126c6dc421798b20e3a0d8c1d117d206ae19485550aae15742f785b30bda3304641833e82c731141128567048503d62d086e881cb30742148d491552081c03b84f108ca11ac13181bf035603f2066c1db091e2a7c0a2840307f236441a984bc8173075c03b81ff028a32ac6da816101ea02e40a98353084500ce007803301ca033410b8163036209b4045832684db0334045800f00660394066821702c60b740d883390b6216cc5d885e504da0d6c14f852319aa11fc2458363188a0c2c6cb829c86b723241c287c884db0dac13641b1811606c214ecba70ea506c60d8857f17620b745d387ae83630b7414e829f036210b44648d43038634a44cc429f831a0a7c6cc88770c3a237214fc8c90c3a248214ec229053a26120b1c0cd0116033410b80e50066003c09c829f1b32058a193c57f0b0a2ec42db8339064e3824332433989f6112a14fc2dd09f6112c2d985e5053e04a448e836b12410a7e08b8338853b14ac2588c45085210ac2a88124842f039400782dd07c90336066800f03370b7438140cd833603340728033001e085c14e8cb905ba0714458850f0aae16046948984853b0efc16e87ae842f003c16e83e2838306543f7419b819a003c16e829c819b003c01980e506b60b7409c83e5019a0a7c10385530382063446e40cd819a081c65c81c10b1503360cd84fb0896085c06681c5056a060c36f429f82520a7a1f2c197146d0d6e072800f05ba04e409483399472243451a831d83d215aa155c2eb13e10a7e3b583bf0d9906ae0038290833f074c0358047028a04ec6db40e585ba003c0728093137d0396007819f067a026c072800f027e0b7427d88b1146a06ac381429d916228e40da8702819b16cc2ab80cc83f7041c21941c183ae13c4291848f153e34341ff829c83370a7c51a412585ca289a072c2dd001e04dc4df40cd8e0633fc4a84033801e00cc06640af828a07fc03b80af01e6075c07a831c819b0b7451d403385ba0494019800f019a060c4c240cd833600cc105800f067a033407281c10b0a0f942db85470b1e0d6a0e0c19b006607b400781c081cb033419e81fb0b02179417282ed01ca16fc1558d551a321632155ca570b1e29d20fdc0cd03da070617282ed1b2e0396463858f1179033619480e5019a16042c285570b6e33c438d850f118903360f68195038207ec0668ba90555033619485550aae17bc2d98cb119e21284066885083f7365c43541c18c3a18bc46240e581ca07ec17282ed082e070438783390e39070617682eb067a06540e08ba90942189a20bc91f12320ce629985b88557365c36041fb81ca0ce42bf85810bde)) (q (ReplayFast.packedGroup 6 0x5ce00785bd05ca184c3e2412d801e0b9417587c30c261e82080c0250c7d013621087b2806300cc0128173060600c40968139009a066c11384c9087e020413682e5145e22bc0808a30833704b40cd865a825b098c09685a71a320efc28e412d9bba00940964263804a1ebc0128263067a0c3c026809a861f00941224303804a317a171c2e50ea109b66ba852b095e0c0c22384290c9202841e584de84c704b43e04031806200940b9c7af137e05cc1df870282e7346409240fb9a62135a018c0250062270c3d980fb077e1c1a07dc0fb00620134340403181f60204012830f001e0cb419e826d00620b9410b8a3102e628ba018c1e9066e0b8c01882e50306260c099826280630b940188a2e84db0cac2ed824705ca09b41df8d1906461c32136ca3104da22ba196c32d06ae1edc0b987b886af0b8c122432d8bb6091c2b787b90a960862187c025067a085c32d42e3866e12bc30982a90c460b2c5f28bf685af0fcc0e7835a81f7009407d8c5e856b1ecc0c7c2a10f3505361f289be81f734642d340b98a7600ca040c8db004a19fc15a813f006602bc040876701260b7417280b9123203ec36640b985ca0bac01980af012624540a68137031e179462880b90da10536369891b01c22412040c033015e193409b814d03c6020215ac02500de04b668c8c5e815f0c7c0964025811e02bc0128938856318041e08d1484c712c41bb42438c261bd2105c3b10e0d067617688b6815f00cc01280af011e196c04780650337184c073c2eb135102be012808f0565009601280af11b5033e16e8950815f0ecc012808b0dad00960cb802480b3076c15840258066009402c80ae8173027c35b40af81161b2a02cc025015e0162040c2dd03350166489814d092a016405c814500ee03ec27781db1036208c04082431a1605841fe80cf06a631b407384e483370bac47f414d85ba0b9448c40fb85ba0bac490839d11fd02be0128059073e244a02cc059175101be172890a80b3155c2c0819d11c500960cb82b50066009402c8bc5093602bc103806e815f1044045829100720a5a037c411178a01dc0574059804a016404583b30e11016602c81db091e148c2808c1d029a175a02cc35700dd009601980fb03ae016410384f1041601dc19e80250a92307455483a7071a022c2bb83b30ab5009613183b3004a022c0cd402580ee13c419d800b095e0b5c1d9808b03d217641f780250e020b8c37a426384c6198a07dc059076607a4045870b011619bc35f405b85ca0b742c88e1d117900c65158e1d115d00960058291052e08c402d8281006203ec14c8025086d0b5e5f886130c46095c2d7405980660b5c187832d06b22952020c05900810d66501839d05ba29d2196c5770306262a16dc2eb13ed0b5e1b0852b0796124c27442b5856a0b6c16b820b067a0cb42a38a9b00650cb62ed803285b704e416bc2d705b60ecc045832386521c1c1498218861f022c38442db85b600cc203881b0b4d0b6e1138032856b0ad416bc3b301161c32079c0f300610ad615a83b301161c2c0b981390e0d0ad604581e907661afc16d82b505ad0b6e21f870d02021c2a16bc72f1c3a1cb215ac61d0afe17bc1d88101148d0ac624d85b91b1e151a149c1c30d7d04062268100850f179417c426f9c3a21d2136c1c3043109a630989f8844f14cc0fdc31f06e504060f4861d0afe16142c385d90bde16dc1b7832919620cfc172846305d611ec11385d0815712fc25d810103bd01c64a98071026e024c09d81fb015601c409d812f03221fda119cc5d069a0f7a055c0090e0a290441d88b30156092a0fdc071027e28f20f1c22d03c6306a0fcc1eb17662fca0f1c27f052e02ec0ab41df852e2fe4119853083bb307468a84db0a91075608f8d7281fb03f40f181be834306841378b5a834309ac1388b4c833f2d6c1348b5081f334741c34069805601a2072cc0d17be03b2064c119019102be68081fb0b5500e601c8c2e8013067c0478009033e068407280f9015e202a0cfc009026e067c40581a1826600220cfc009026e026c07c800901ca0514247857b03be043c0b040f9801204cc42d40e5801204dc038c2d71381002600480710a7627040cf8071063e00242038e1b0525033607c861a80e322cc004813f001203940cf80cd034201c44dc41a180120394299819f03b606840ea81dd030627320eec1d505b20024299819f153e100c1fc848f03ba35d42fd81ad078613820eec18313a907560048533033e2a7c1f78d55019a25cc37088e903f10396004813f03a901be292806f03b630740ee842b01c9085e68c809a8423076c6a741ff863e14cc20382b108fe35340d28dbd0b9e0d646bd80a0820b03bc0e6810483f304c4473419f801204fc4e0819f032a06343ff41d590b6067e09e8009801228f20c3c14506f60f646bb83a103f1047666d802b04ed032e6998122817b11446fe83628013002404782da80c70aa420e400991660b6c097800905b61db403180bd0a6e0a1c1b9869b063e0dc43d340bd80c6002416d87cf02761cf405e81870f0d02f60a2824305d21ef2004c2db0012024c0c78557071e1c12004c0091485018e00482db14860754031831f023a140c09d80bd12a610e4065883b01562e5208ec21105b5032e210890e80c70474065400980c60c3c0048893033e22040c2813b0fd5) (ReplayFast.packedGroup 6 0xd4c05885f7188e02d43f8882f104102be16e82e51321029e19e818304a9027e024806d1a32016c52b404980da017c68c804100b6021c0a780310092159404f89890c162ec4172857f0452273a04fc14f0062021c02d806d0082017c68c80490aca029c43f809f0bda0c944b640a783de182c28d865a8083029c02087b2814f0104036805f1a32021c05780a70082053c01880490e9e027c2f6854f0f1e08a43c140af80b601043db406d80820cf4036405b80660c7c043805b029e00c40ed848f10b20ff420b80af0176346432d818305ca260a05dc087015e010462f40a785ca0b743dd40878082053c018833d0b4e3464097809a80db026c02fc14f025e00c202dc34d069e040a02cc14504c2005c0b04041829e00c40948041009f053c0988030808300cc0a7803100b2016c09580a7092a080c020805f009e091c14881d5029a05f40368de91a2a2fdc218816d03bd01b624a84ad094e144c0ef812319f234ca027c14f0062016c02c8495008204ac053808f04060cf402780bb010e055c0be8bcb19de03342a2404f892a13a42a280bd103501060208235009e0d9202fc319046a013c0368db1058101060a2804100be0bca053c18f00c1016e019814f006204c402d408985ee329202dc059029e00c4101808900b6349c60e8aa906c6124c05884e880b70164044805b073e07ec047833d04aa295c16e85930426164202dc14f006204ac02d4061840636a42cb405b8116053c018812900b202240a780310406016c0308d89014e032c0cd80bb836e06a40a340a780b2022402d84e880c313a4030806d183e05ea030c1fb040601846d48597014e021c06c812302da02fc5e540a7836e06a46da405b829e00c402c8089011e07ec101833d014e362412a8a5705ba0d2c02d40a782b605c40a7803100b202240fd80a7040601dc11581590536119c14b8c57017505c601482c282b70164241814f00620224101833d02b636241e284e7098e0ebc2fb415b80b202240ad817109cd056e044815b034601b460f8b1a82b7056c58d41a380b2124c0a780310112080c03b84e70bf60b2462b81551aba09ec12c88248337048c04380d900021fa40bdcc8502c9051e1bd8d2e81972f3427140a785ca20e2044c059029e00c419e808f0112029c19d8225023e0e22053c145025215140ed831f072604ac0d14089829e00c4094808f00b20cf40448247014e032c0b681dc8197053c0188089052204ac0ea80a7011604a40478059048e0a440a780310406032c0368cbd183e0594219849307be048a065c3ef048e30ac6c68b2b0d560ab403f855d0bda33d442040a7829e00c4044829100b204a4045812b052e36a414d8039014e01b40cd80cb098609ea065c29b02f60592053c2031aea30ac2cb823706c502260a780310252023c02c8203067a15140ed831f0726102c09580a701120f6c04381b7034502260a78031067a023c2a2831f072602241018059025204ac05ec48f03b6068c27281b70292114426383af0245029e0a7803102560cf40478545063e0e4c1fe81db0252016405384d70292068a053c33d029e00c410180590252023c2a2831f072604ac044848f04f609f45ef8a890536032a044c33d011e151418f839307fa102c02c8d75014217ec0a78031040604ac24781db0252068c0db84e5010f0f1c5e583a5024501660a78031026200cc02c814f0062080c05380890602021c60d80bc814f051c0538059058a053c01881290b72280c0a6c2110365051e0438058817f08c414b40bd858a280a053c033067a0164162814f0062023c09585490a8e02fc18f81db04060a440ea80a70936206c411850d017a048c0db8db8814f0a440ea833b03b6080c0a386450116068c0534147863e06dc0a48147024609fc218838106c502fe27884ef0a810166047814f006204c402c80bf02990846015822d18360a5c5f1827f069a10520d9c22d18360a5c13f818b082a0d341bc8478817f0cf42a4814f0062080c00785771b52165c094818f025602fc5eb89ff0c82093411885f718aa0a5a05fc33d0a92096405f89f7032e26a205fc231052e368413c405980b20532053c12905220cec18f81db0406380461c8499090e029c110836300da345460f83af024606dc09580be833700ac158405983b6053c0188203067a003c0d9831f0a8e01641c9850307fa029c6d4859713fe08c4185418f85520aea085c7c30f7e027c3a8410183b2347a018c2dd0061021e1628a54806300c409f8031026e00940408031010e1ebc0198101021622c40c7859114e20bac1ce8a00831f28e40b9c1cd1b361622085c8b1020228d4057810b039a03bc1958073067a05cc1d883910be616340a18bd30b72084440d417385da29da085c5290b721202080c0930e05021e0188101027e02040498173021604dc00781f30656021c17585610336063c62882428337158c2fa85610aae0b940cd819d998628aa085c093026e003c08582e505da0bac51782691495042e00780af021614742f9855700fe07340ce419b8e1a0e3c45d410b801e02bc2d3810b141a330c2844173812605cc007864d0b4e063e17682eb0e1203844fb4173801e0cdc013864d025b0bb4525404d809a1ee2080c03101020094080813f0c9a003c057812d02e61ecc1d883490be6179404f819b0c26063a0cdc13705c5))) (q (q (ReplayFast.packedGroup 6 0x2a013c00b025e00f4006c0330022003401382dd00ed009e00680110ce100360c68093001604c400684f700660bac32d802703c626a2013c129001500960ab89aa801b13b416e80330016196c00689c71b520784025882301061234607804507fa0d4c63c80a1137e185c12982d0801b00cc17682eb001a048c4d7400b80b6009c012818d11da009c047800b004e0094018818d00b200cc16e82ed05d626fc37489c5135217fc07089c68017009c047800b004e009401880630079019649b86e680c707d467f818d0aaa193c304405b811e009a005c027011e009c012818d001500c604580278066009c018808100ca1a541768771031a0b943b087690c42370c1ce87728063009c0188779004e00c4032805b0a32018c019869919fe15742f682f90b51016e032806300b60ca40138031006601bc34b877f015e1ddc0cb81c50efa086470c877a815f370c176877c80df009c0668027006601bc29d87b680df019402d81f5004e001402685f90be6183c34c4065804e00c43bc8027031a024c3c74063804e091202dc027000a1ee2013c033004e018c16e806f00b6243417580e111f9018e013805b077e0bb4172890b11da244c6e1891480b7009c3658093010206344764027804e016c19581f31c41009e02d80310066009c03180650dae072c09f86e918e60be417586f480cb00c403182dd0066019403bc95102460bac4a140658066024c018802700c60bb40328123031a039a032c2dd006628dc0b582aa80c7018c049867100b30b940c689bc804f016c01382dd006200cc172806500b21b5c4a88123019d016602d802705ca019401981cb00ee1c1c105834900b20a1c2f9407785ba0cac0188033012601dc09180af04260bac4fa40af9386027c1a4407780ee26fa032c7011456024c10989bc804f016c0188033000a009c0e882e500be33fc2ae85ed05d627ec17c8a30804f0014013870c80bf00144ad405b8066017c032805b015e0efc05c813f138d02e61df853b1c320aca057c05f00ca016c05780b90ac902be1df865a80b70cac01880af01a2016c146895881a30efc06889391b8603f2068c3bf19fe0bb42aa85ef198629146e189c2815f00c43388cff0aaa0b942f7819c80cb017c0028065149e00141df89c91b8600143344065800a0b94518405f80be018c38580310dae06343748dc3015d018e172870080bf00c4019809300be018c06c8607138d018e013806500c5033e4aa8643128501de51a835112a10196018818d175e10844aa40638126193c5d7405f80be0634018867080bf024c32d402780620014336809300172724002c0110009001e29584b101ed0016005800701a2002c09880070009002e008800712aa018c01380070016019402f807680cb009c031800701e2002c032857705ba033a032c779020207ac70e8064801704a400541018efe0efc36c40f1800e03c4045877881e3001c031800b0252009c0f5807680cb0efc35c4063801600cc1aa8064804f009c00389388017001c0188025000b1de4031800b0062001203bc26f12b100161df80070dae00cc00382dd05ca2544002894e80cb001c07e4063801600c400384248017001c01380311271001e0058131020600cc00581ff0a5601940a7802709e2040403b8207156a185408d8aa9052210a409c8006801706340198027029e049467f800b02060d544e382e5137a0c642ae85ed19ea0fbc61c8d3f08e20b7403280f1137e018c2e9400b85ba00cc0818027025a196c00589be825b04b40a680f1824a33fc2ab85b305ba00cc01380f1137e0cfc070809e824b0634092400b840e0cec03b84f1095e0564005412580ca04920accbf104fe16bc1d48c4a82030404032c18d020600cc032814d000b12bc19b807509e20aa45f882cb04fe0a043118005008a0ea46f38d1e829b009c32d412d804e271c0818065029e009c2e1865c80cb009c0324125804e1ba2091cc1b050230ec116859f0089040e0c9818d004e2712080cc5f004f04bc01340cf80222542057c1930e11009e05780271b86193416e8124804f02bc01982dd004e0cdc1f140af806202bc07e864d019d03f61768956815f024c16e80af01fa193438140fd815e024c28e40af815e193407e8cff0aba17b416e813f146a16243268137116102be07e82dd006633fc2ae85ed08ea00c40578a3701c20b6a07ec2dd025a193451c40f78402350c0b182251a4e10a41e98d2308b103d660d822d04fe11dc50e40d9880e187c2bd82b7010503460988024819b06343c7403d831a1ba2003c007007a03f204fc09f1385032e0e98186817f386411e40bd802e132a053c1eb014d00c60a7803081770bd40bc404d809a1d9a029c3f700a502c61f98a24815f255c6578a2c814f07dc0f988fa813f0a844d4408781ea26d2036cbd500fd017e0f3892e80b732b4523405985421bd2027c655115901261da820c80870cac2b740118022053c09480308023013c0088032808309fc26b401180da0cf402f810100863464020832103b201d402d8087029e00c402480a7013e26240fe814518ae0fec02c816101ee0044068822517ea15142508353016217dc62380b510c1027e020805f067a01b468c81010092027c05380430642076403a805b010e053c01880af03fa051462b83fb00b2058407b801101a208945fa85450942) (ReplayFast.packedGroup 6 0xf1c02181390872087c09984d7006a136c07a809500f6015423782af060e2f6c2ee8b11015b2c540ee8b1880f7075c0a4848302c100d6189834509c60c146a3844f06a604240888e04804307ec00a8313012a04e40998129006a00842ee83a300f60a5c5ed80f508020c1c180834509b61374698805515e900860948133027207ec00a803500420a5c207809d052e316c13b8aff160a2bec1358168804304a4099813903f6005401a828306fa027421c8aff15fa2c14132816902f20f1c57c8bfb1a7a008421c8b7d072a2dec63a815a813b079c0fc407b8bba01ec14b403595fe0c4c01a8c8b041602745808b05088a09ec4fa409d840e2bf201ac21915f2088426480ff15ee2ba418d8b00802b0a0c09c8133026e03fc102821304ba02b457f8af915ee2ba400a803504422c04112809c806b2bfc141803502f22bf2056c1370266078c0fd8137026604e41028213006e097405681ff16762bbc01a8c2116a203245ae40ad840a2cac09b8129026604e40fd8205042600dc12e8283006a3084056817916ae0464489819711d902b659c8b41187a30a40ad4037881e084201ac13902660e8c2ee83d9081e0a5a017c283006a2ca45928aed040600bc01b8b2f18662ff454683a90a620a6201ac36d006a2bbc11280ad029e015457542258ad2168c0ad422196022be406f8af6843309c4580421387ba2cac0f14205825204e40fd8133026e078c10983dd1916067c1024213991609ec6bb85c5042308bc620420b954a0eac21b83e90531081e57f8267160108160cc89f684072c940bc8b2683ff2ca46ec8b3a833f067c138826516a506ae0e381aa83f704dc007813302d507e601e847d077507c661981e7984200f464d41e3902a07860cb883e83bf070425a41dd858e10d20eac6a9102e207c23989c683971e0436d88e103e6066c4b841c9832a06640c289768383065c0ca8183101d06ee0f58732817b07ac17840b7816e02f20d9c6f1033627620d8c8ef03e61e420d5c3690b2906a61888308834700c40c1800e8117022c04f4171801202e20b5c195010502360488058810322d404080f705aa0234363816b01221d6a0b5c1ed19fa3252046c0f705aa23240b5808d0eb607c44428215038105ae0b580f7801203da0b5c2d5119221bc6b2808d0bea1d6c2b18cc4810318b435f808b0c5a1afc040809501e102062ca833103da2eca03ec12f026e05c4040813f00fa0fcc004816a8103024c0048081026a05aa058c34d1b3d013e02781a307ea02c20d1c1bb144505f635e83f30dfd0566259874d07e61ea207ec6c5057e1bf205ac27b18c62eea037c06f032e003a037c17d027a03f40be813301b201b405a812b00dd02d6004815903d23872042c0b50109067619881f883370cbc7104005800a34da038c00500e100260028008831f00141694187800a376a0c0c005101505f6002885a82f700146bf4179800a309a0b8c00510d905b6002876c82d70014493415b800a0a8a0acc00514fd055e0028726829b0014153412d800a267a093c0050f79049600289cc8247001452e411b800a297a085c0051185040e002869a820300143ca40fd800a277207bc00511a103c6002875481cf001444940e1800a22fa06cc005119d0356002873c81a3001442e40cf800a1bba066c0050e51031e00288468173001452040af800a28f204fc0050e09023e0028a288107001441d4081800a1b3a03ec005124501de00288f280df0014492406d800a29e2032c0050fa1018e00289de80c30014540405f800a24a202dc00511a5016600289f280970c5429a8344808713cc27a80a0807b024404a821d0b320f3401e844307a20264021804b0ebe1dcc3b787650ec2079c2b5404b922a23b40f589110ad6241a021c44307aa0f341e88599078e00f406a821d061214b404c80430096016402d89c70302263202dc05b138606044c4405b83e60fc42ec86e903a207cc03f85550aae2ec42c08ab117e626fc4b684af088e02ec0638c6b170101664bd81811369012e3c781810f05010e10e809907a20f5440a8841107a1aac1ea804a807b14b401e8042809713dc2cc844300fa060c40386a710220dd4022c5cb1751010e1028c96807b14446654033800a22ca018c005130d009e2038d46804b11043a5401189a613542678ba0801f00144e0400d89561782005c3f307e2222a002c011001a023c007800b000a24e40f6820e801f001402f400d806200143bc800b000a0efc49c400b800a003436b4005801604c401280270066002c00282dd05d633fc2ab8d3f0b6611c40078319073a00f415482bd057200740308043067e0ad402281b113e9011600289fa807b33fc0e48005140a28040c681ab1356023c3ce400f804a009c6e38cff007a06342ae85ed001e002c4de808f024e042c0d88a2a807b00145184025801e0634005812f138d003e005812f031a002c0198025008a0ca4006800f0392054409882dd0cb6123401e8da3013e01b201ec03312e20bac4d581850b9a2062007c65905ba003a012c18d001600cc0258045065200f41598131091a0b7467f82eb0aae16cc19f80251b46027a01ec00d067a00f412a404b801a0b74025818d001f003c376404b801a1472007c00f05ca0bac03286ea808b00cc16e82e505d60634002863313a626cc49b89da807b15dc04d4031825e)) (q (ReplayFast.packedGroup 6 0x227c314861c80ab0bdc452402789ee009c0b88091009601ac584806309ee05c41e782d5012a0154548840d017d018e27b802702e20b5404a821d009602440358077017e0154584405d832206144954027804e100c1fc83530a66002418a834505fe052c0d683c309cd009e013853302620024045857d17b201742304027804e002202ec4d9034e069402e402788a6009c2be84550a66359c02583cf04fa018c07c40278a660c542be848b196e11546b3834500960b542648167004e08e402a819f0a7a10fc05680b5016e2ddc1428b74816f0a2c1448b82816b269c0c68940815b2e1c5c58b89170a097c57540a3838e07ac69c8e08810b14e410d407b838e073c073407583b201d40a28201182a3064260863918da15240bb83ab00f60fac01480d70c9202140b0406d81b20fcc036408b862a002203dc12118d901de29f83d104ea139c2b88e0c80c70f441d4827a80bf0e5c6344045808a01dc0fa8062808b07b40f4805e803338740194017808a1622009c013001a00ca009c17107e604d4045400d803204dc00689b5003204dc03d89c700260fc409a801680f7006400b81fb012204a409b807b19460b5402580a303621e4449d8e1f1395012e199804a81470b640258333137d01ee00c8133026e01ea050c199102901ee40a801f8332271200cc01703f602440998137003e01ec0ca8019013b382431e856080f7065418a81e305aa14d40de84088033063439a82d50031007e00b81fb012204cc0948195003d00be53a849f14c5007e00d82f11081006e0f481ba802f005c009800d03f6024404a8129026e1ba437d801b03561c2a00dc695063a1a7a00bc01303f6024404a8133025204dc00d85350a4e005c0ca86e8802f1aa435180170d21006e0fd809502661aac0fd8315037a07ec04a81370dd207ec04a865f03f604dc04a8ca3032a1bb416c86ea802704e40fd8091012a04a409b89c30026083c3834019832e1d0200bc197032a1ac41938862802b06544e2400d83f60c4c00a810f1a8e00341a24011832a06644f0400d803207ec1898015021e0a6413f830d052e0e2c099801f020e03cc0488139025204dc008800d002e006c017804d8a8608241a980ac803704dc0948133027207ec0488015021e0a5c1898299003e005c006830d020e006c017c8730a5a070200dc01f02ba10e458a804d00f603d200bc01f05aa2f1410e815d08720272006c1fb026600540878297003e04e40948137001a2f1410e815d01b900360798015021e0a5c0fd8313053204cc00f80190022024409b800d0f1d004613f830d060e0e2c0868107002e02dc2e381bf02a602840aa8e03005e02d2006c1fb026e271c00c801b062600540878299060e04cc6a3809503ca0324008800c805f094440e400d83f60c4c00a810f053209fc1838297071604cc00f8091027204a409b80a1001a00bc698400d8a2a028c2a1800d0411004658480c100220b341d682ce8023036c31284e5002206ca06dc9ab03361b9a064c1fb0032006c1898015021e0a6413f830d060e0a5c1c58133003e041c0488139025204dc064815d005e036c06ec4390ca62c5206dc87300d636ac4d440c9806a06bc23780a1015a21cc296806b1b5600444d740ad89ca150a01ac51502dd00be00a810f052e0e2c0fd8313053209fc0508139061a04cc00f8107012a04dc24184890a8600bc0ea4019803607ec1898015021e0a6413f8307052e04cc00f8d47027204a409b80ad003200d45e2821d02ba02760f1807b81b62c5201ac1fb062600540878d47052e04e40998299060e09fc00d8019068a0c3400f8107026e150c43980218392078a00cc38b003e00841ed8345003227d2010c4d7068a052424185de803700540878297071604cc00f81fb012204e4094813704ba2eec286802100360f7404e81088037007c12e8bbb0a1a0c4c087829904fe0c346a3810700360d142a1887303bd00860998015021e0a5c00f825d177614340fd8313053209fc0838091027204a409b802104ba0e2c1ee837f0bba027406d8b5d04ca2d5a010c25d061a007c00d8021005f21cc0e440218872150c06d8b7080372eec186838b003e006c701830902a613941a98208802b07ec0488139026604a409b8015094a008401a802f00f6032419a852d0b32213c595883c819320f421c80c901b62d8c0c78b57165e322c06f8b4081932ca40718b5a80f7110c08483b70872036c5b1402f806a00840fd8015012a04e40998129026e00bc4128195135100be189830904f609f4645822d165610e418980ff107a03740178b62806b07ec00a84a5027204cc094813700f6097401a407b815a0244209807b07760324084c8150e7603d63f98841033a210a06ec7f30842210a064c3bb0192036e0ca8652806f0f6c677803681932cbc06e8b40815b07c421c407b874a0d741ed803786fa0a5a01ac1fb002a0c4c04a8139026604a401e83c7087203d410f84d700f6015401a822317b609dc1808c8b068a137458b8b0b01b62c3201ac015078e03d40fd8095025204e401e8439043e135c099831300f6015401a84d909ba0d14180833317b617745888439015900d600a83c701ea07ec04a8129027200f421c821f09ae04dc01b807b00aa010c0488035068203240db81b908da2c3c0d3828f0229032600a8137025207ec048803d006e) (q (ReplayFast.packedGroup 6 0xb1402880b117c61fa45844041852e2f6c03b818b008100ce05b82c5023a001404a82c500c2011c60f800d001e009400c8033053604ac053843915622c545d886530afe01146f54033800e001404a82c500c2011c60f806500d6051463f803300b2130c58d4033834a01ac12d8bdf02e90066032800700320b14030800500ca1664035852d001a001c02884190066014c5c74033801a019400380510832004c1628061000a16640358025163e38242b085571752015200cc019000a14b40314019800a014400684430831001e0098019004a0014006800f00ca001c03a80a3065e00cc0538653175e01c671086f280670cbc1628061001e00142858599010605fc0e54019800a02540958005001a003c0328025000e01d400c803300e21b540c886a880e3003c19780051c4207dc0f782d913a616644b740339c1215840ca818d0aae2fa43524019800a00340078065004a001c03a812b003238242b08195031a17944aa86a50b121f8200cc06500de0014095800d001e00940038075065e006419781f71c42003c3744019810606444104007804a0194007800d0026001c00c808f00e200cc1cc85610aae021a019c12b00660012038c065011e003c0598071016d023e003808b85b2003c4de401980ca00941978013000e020c00789c902fe003c002859900321b6c09582a511c1020e007800d000a1b54438893f039a16644958805182d001e0098025001a3824022800680eb271c7048bb1030606342bf893510f616641de8968804b009400980610d310096032807500a201f40c1819500c20034012812b010500960068061000a022c2ab85810049022e006800f055a01fa012c0250eb61e2c1de85990fbd00966c58135004a166470740838e861cfc0b9873080fb003c030878e80eb01d4032407b83da387203ac07500c2003c39d81950f1d01d6162800d016e0f545e880e504f501c624680050a6a352a037c1a90009019603280610f690196032806d801e2712032ce09176215fc04e800d000a0e1403240079762001a032c0950d7d018e00283131a8e0d12024c04517660122030c0910009017644b810511ed016e0ca81830d4d015607e86bf07ea05f2029c00f001a271c005889507e6014c50a4045838a0a4a004c00916c100de28f8b4f01362d7a017c0050686306404c8091062200dc04582c5015a00bc3d684b709c611c402289c713a61bac67e8dac808b011438a8a67038a33f41e44045838e35642f185eb19fa153403f8716805f015c05680c10f5a299401785fd0e2500de18b8004806714d4013848d09c613a445583a1045a00da018c3190529006602e880302fe1fe200bc49f00aa0ccc1478de080270254002400f81320012004cb5b05122bc2003c57f1bd500160b88005015e04fc0078005015e04f40b54005800a003400980070012005c1f986bf07e603c40f9843f033611cc31d810b00da00f402d4017800e0034031809f1b3613f2004c0070026003403e8009020203c400b81028013003400c8007001a018c03e80e7019e16242f5854d00fe033a003c00d0126001c0048019001d001e03d800709fa0fcc019401983d60062004c013020205b4095819501a9001e2f6854f17e6003a002c0090172001c09d800f000e04f4057801302560014006813b1c3a004c07380f7000a0062003c08f000e00c409f806e806300c403e80608063045c01880710166074c0068045016601c40658076808b051414d8c7b18fd001e038800d000e00f402281d300fa04fc05780d7092a00c40a284b7028e2fda031c1d1039e1afa018c083030a00c2003c00700ca0602030c0af00260322003c065000e02bc00980610a5e01ac591406180fa01c40e98065000e02bc0098009001a05ec06b8d19092a061c03180a902c2050c063806100b601d406640c7818e03440c2812c818f18ec06a80f10bd2040a032c007015e004c0388009001a0114097807d018e035c68c806481af004c004812301c2049c16b811a818f14bc0b1406583a6051424a824902c208fc05484b100c7018c35f81570206033440985751985018e03180610c760192031c24b00b618ec0784045800e02bc0638062800f01c4006813f0262035c063800f013e0024003804501721b1c31a40c780e234640928195018d035e09f81808193085c03840c180ae02b44e840bf84ba053205dc25d068d015e1778056816f0b7c02b405f84e2015a011c02300bd02d6089800880a30b54004403d80a214b419b834500a20a7419b84af05ee1814165802b04ae014429684af007a139a04dc26b00ad0146028807080eb074427583ed0b110146028826d015e1934009809b00a209b4326800900ea068a028c337095e14b42cc8051016a02ec1a240b5895e1934296829f04da18c40d781a50166139c075815e816700340a040ad85ce015a046c3a10df101de0d0827d00ad018e009809a80b309ec0cf805780b2015c4d440598132016202bc05700b2065c0c1806280af015c4fd406393ee16644bc405780ae003444f405780ae018c04681ed1c3a365c2bf8bb100b21e6c4fc8ab1009627c2031c06300ee009c02b407780b2018c04a8077032a04f441640778c5a1bd2031c05700c6282402c818d00ed018e02c808d0f3e060c4bc8195105606344aa821500c6240203bc2d51285018e04a86f50166) (ReplayFast.packedGroup 6 0x5012a00340018045002200240008007001a001403f8557031a00840c1858110ee24c41de859912bd00260018009025600440068045000e0004002802100a2002a004c0030042014400180610002001c242800f001a0022008c00700021c0a007c003000e000409e800f032a1aba007c01b004e00140018001000e04f40068045001701fc0ca800b0aae21542cc85811b16215a005c19503062022004c045041a16042ab807f0d7e1c6c70e871e80070004003800f137d0006002833300160004308801a8003000400183ef000a002c0988009007a211429f83d100ee01642308dab087a0d3c61a801d09ce0b2458440098016004c001800500160214007800d004206644e3889707ee26ea000c009003e00dc005800307de0024230801f00ee08ec000825700b10026005813d0262001422f80591916003403b829b08ae14fc00183ef002208840ff805700be2cf40048b6302322422008c00b000a14fc00c4003800a0ccc0058131027a00340018345108a117422f807700b20a6c64580a50025000e002800b05f60bf418883430022116c03b801717de000c583800d000a002c042845b00ee0e0c20d83e1027a04c402c8c8b08a610fc00a8b5b167a2d8c1cb8119017e16942134015801604f4098845b00b2322c03b8c931aba0014005845b08a60254042813d001a005417486ad109a1f9c0da8832802b002c09e813100b2322c127843f00c2006405d85ad0b82019c21d8b1d00462c82008c0050622002c04a8131027a003c0068011004a02b417480151376017437840258dd626dc447810511dd00561e8807700b2324c64580a51029004600283430622002c04a806100422c7c589862b005e0f442d6400b801e002c00a801100c200340128a4b0f6a22dc41789c4802b00f4002809500160044030800f001a00a400a86bf0dd21c342f383bc802b003400780610022002c00a40298f6e1d3c3dc807b0f1d0056156807f002a15743db874f0bda162200ac2ad00fe15542ab8cfd0b0237ac4e4400b800a002c29a800f0052005400c4029800a002c29a802583320062010c1950031002e00880050666025455c8021062a0184007800d0832002c4e38b6b008a056404b80548017003420c8061001e002c5b5815907e202f40be4021837a0012005c41900162daa008c00f1386001404a8707001a01140308011007a001402580970fb218b43eb401f893e0012008c00f0022006200dc00f0032065400f4019800e0184007800d0032006c012812b004210143a087ed10a607f41c2857f19fa218c2608639023e2fd2012c01b031a0064009800700c2003c0068005005a0094251895502a221e43be88df01de01cc0e183850afe17bc2bc8cc312ce30642938201098218e44b2841f09d60312012c013003200340028025148a244c45b8a1706e202543844025803201843da8061000e0064009801b005a00340028095008a08342bf8a370bde060c4c58025122629146618a4c804b00141898201098218e41058bf4803701b400cc00f032e064c49c8197000e003c4df80190312065c007896c8033004c00c801b040204ac0cb8061001e10e432984cf16de2dc401a8b20803705140078005003600946b88bf505920254014854316360ccc24f8345007209dc017402983b60b2402c80eb06f605840af83d7093600e413b4025803604ac0748439032e1354007865316c5006e0958197001e00342608639016a22340cb800f138e00344e181cf07e6006c2e485e509a613e200dc41f089213341198b688033065c0098007001e02cc0108405103207f40a280190982356c31c4019801e065c410800f001a1f8c0308739000a33f42aa838f012a1aa2009c013027a003c40a4013827a0782003c0190026001c09e8197032a20fa00cc013000e04f400280270036065400c80950d65006600981950036001c09e8005004a38245d8857f1b16025400c805a804b004c0ca801b000a001c09e8061012a1a4200dc013000e009c09e81951082004c003813d004e06540028061004a00a4197813100363882014c06117d21d0a012c195030615542ab8bb10b02382439b87430b32362c3a240198b321ad2009c08b000e004c09e800f0141004e03e832f000e04c4007801300320094013806f138e029c0384025800e01f4197801300320014098813d001e003440f88f713ce331419a85610aae37942ce81c901560dda00cc1f7001e01b401389c71c421ba2003c2e1000a02dc0188065000e0184007800d0032014420c82c5163e011c012802b00d230dc01f802900ee31dc0b28339192500a61398cda804b01ac0a2804700a2106413b805906fa0f5469a8241016612540fe8165186e00a44248174803300c400c8065000e014401282c5001a014c0278e0901022ec42bf83bc806301940038033092a00c411680b680670014003809506260194028800d016e00cc020822f0462012402c83d5078e010c01d80630532022426e808d04fe03ea01dc051082a2c243f4803b00f20a3c1a08b2280930014006800f00c2019401280070032025405b8051008209cc1178033062601d40318299061a09fc024829b0256346c584815301860132024c2c517be0cbc5848b2b01da1fa40598be301a638440f5804880eb))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19301 : (runProg 6 (evenMask 217) (s19301,get4 s19301 0) p19301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h44 h46 h64 h72 h76 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19301 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5349,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1592 93),Z5775,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2770,(R (R Z4158 u39 39) u103 103)⟩,⟨⟨(R (R Z696 u10 10) u46 46),Z5449,(R (R Z696 u10 10) u46 46),(R (R Z696 u10 10) u46 46)⟩,⟨(R u109 Z1906 109),Z5868,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2975,Z4659⟩,⟨⟨Z1114,Z5547,Z1114,Z1114⟩,⟨(R u109 Z2319 109),(R (R (R Z6742 u4 4) u68 68) u71 71),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3205,(R (R Z5165 u39 39) u103 103)⟩,⟨⟨(R u28 Z1418 28),Z5679,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2553 113),(R Z7222 u10 10),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615,Z5247⟩⟩,⟨⟨⟨Z88,Z5372,Z88,Z88⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2796,Z4426⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2047,(R (R Z5996 u4 4) u68 68),Z2047,Z2047⟩,Z2999,Z5072⟩,⟨⟨Z1187,Z5575,Z1187,Z1187⟩,⟨(R u109 Z2364 109),(R (R (R Z6775 u4 4) u11 11) u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3263,Z5182⟩,⟨⟨(R u29 Z1477 29),Z5702,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2603 113),Z7840,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3690,Z5275⟩⟩,⟨⟨⟨Z455,(R (R Z5395 u39 39) u103 103),Z455,Z455⟩,⟨Z1763,(R (R Z5830 u39 39) u103 103),Z1763,Z1763⟩,Z2841,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨Z933,Z5490,Z933,Z933⟩,⟨Z2187,(R Z6084 u70 70),Z2187,Z2187⟩,Z3044,Z5096⟩,⟨⟨(R u88 Z1249 88),Z5608,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u80 Z2471 80),(R (R Z6814 u4 4) u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3311,Z5205⟩,⟨⟨(R u29 Z1501 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2654,Z3793,Z5295⟩⟩,⟨⟨⟨Z556,Z5414,Z556,Z556⟩,⟨(R u44 Z1820 44),Z5849,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2887 u104 104),(R (R Z4591 u39 39) u103 103)⟩,⟨⟨(R u28 Z998 28),Z5521,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6568 u64 64),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R Z3100 u92 92),Z5133⟩,⟨⟨(R Z1355 u92 92),Z5643,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2519 113),(R (R Z6869 u4 4) u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3462,Z5224⟩,⟨⟨(R u93 Z1536 93),Z5747,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2681,Z3868,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1604,Z5784,Z1604,Z1604⟩,Z2775,Z4182⟩,⟨⟨(R Z776 u71 71),Z5454,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1940,(R (R (R Z5958 u4 4) u68 68) u71 71),Z1940,Z1940⟩,Z2982,Z4679⟩,⟨⟨(R u88 Z1125 88),Z5556,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z2324 109),(R (R (R (R Z6748 u4 4) u10 10) u11 11) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3209,(R (R Z5169 u39 39) u103 103)⟩,⟨⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5683 u39 39) u103 103),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u113 Z2557 113),(R (R Z7267 u10 10) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620,Z5254⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5376,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1736,(R (R Z5818 u39 39) u103 103),Z1736,Z1736⟩,Z2815,Z4446⟩,⟨⟨Z883,(R (R Z5473 u39 39) u103 103),Z883,Z883⟩,⟨(R u109 Z2110 109),(R (R Z6010 u4 4) u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3028,Z5077⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5580,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 Z2385 45),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3294,Z5186⟩,⟨⟨(R u93 Z1486 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2613 113),Z3735,Z5283⟩⟩,⟨⟨⟨Z502,Z5399,Z502,Z502⟩,⟨(R Z1788 u39 39),(R (R Z5834 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2862 u24 24) u64 64),Z4531⟩,⟨⟨Z959,Z5497,Z959,Z959⟩,⟨Z2235,(R (R Z6170 u10 10) u11 11),Z2235,Z2235⟩,Z3052,Z5101⟩,⟨⟨(R u93 Z1287 93),Z5615,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u49 Z2492 49),(R (R Z6839 u4 4) u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3316,Z5209⟩,⟨⟨(R u29 Z1506 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2663,Z3827,Z5301⟩⟩,⟨⟨⟨(R Z560 u76 76),(R (R Z5423 u39 39) u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u44 Z1826 44),Z5853,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u113 Z2933 113),(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R u88 Z1022 88),Z5529,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R (R (R Z6713 u4 4) u68 68) u70 70) u71 71),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,(R (R Z3104 u92 92) u108 108),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z1360,Z5652,Z1360,Z1360⟩,⟨(R u49 Z2524 49),(R (R Z6876 u4 4) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491,Z5228⟩,⟨⟨(R u29 Z1555 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2719 113),Z3877,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5361,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5790 u39 39) u103 103),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,Z2780,Z4210⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5458,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1967,(R (R (R Z5966 u4 4) u11 11) u68 68),Z1967,Z1967⟩,Z2986,Z5057⟩,⟨⟨(R u88 Z1136 88),(R (R Z5562 u39 39) u103 103),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z2356 109),(R (R (R Z6755 u4 4) u10 10) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u64 64),Z5173⟩,⟨⟨(R u28 (R u12 Z1427 12) 28),Z5687,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u49 Z2579 49),(R Z7500 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639,Z5261⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z5382 u39 39) u103 103),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1751,(R (R Z5822 u39 39) u103 103),Z1751,Z1751⟩,Z2831,Z4466⟩,⟨⟨Z907,(R (R Z5482 u39 39) u103 103),Z907,Z907⟩,⟨Z2133,(R (R Z6018 u4 4) u68 68),Z2133,Z2133⟩,Z3032,Z5085⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5592,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u45 Z2398 45),(R (R Z6803 u4 4) u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3300,Z5193⟩,⟨⟨(R u93 Z1490 93),Z5715,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2617 113),Z3758,(R (R Z5287 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z506 u76 76),Z5404,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1801,Z5838,Z1801,Z1801⟩,Z2868,Z4550⟩,⟨⟨Z979,Z5501,Z979,Z979⟩,⟨(R Z2239 u108 108),Z6428,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u28 Z3067 28),Z5111⟩,⟨⟨(R u28 Z1322 28),(R (R Z5626 u39 39) u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u113 Z2508 113),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3375,Z5215⟩,⟨⟨(R u29 Z1510 29),Z5735,(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2671,Z3845,Z5305⟩⟩,⟨⟨⟨(R u45 (R u29 Z628 29) 45),Z5432,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u44 Z1835 44),Z5858,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2946,(R (R Z4635 u39 39) u103 103)⟩,⟨⟨(R u93 Z1070 93),Z5536,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2303 45),(R (R (R Z6725 u4 4) u68 68) u70 70),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3147 93) 109),Z5145⟩,⟨⟨Z1406,Z5657,Z1406,Z1406⟩,⟨(R u49 Z2528 49),(R (R (R Z6880 u4 4) u64 64) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3501,Z5232⟩,⟨⟨(R u29 Z1566 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2748,Z3881,Z5326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5367,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5794 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2784,Z4302⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5462,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z5980 u4 4) u68 68),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,Z2990,(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z1167,Z5566,Z1167,Z1167⟩,⟨(R u109 Z2360 109),(R (R (R Z6762 u4 4) u10 10) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3258,Z5178⟩,⟨⟨(R u28 (R u12 Z1433 12) 28),Z5696,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u49 Z2589 49),(R Z7626 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3647,Z5267⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5390 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1759,(R (R Z5826 u39 39) u103 103),Z1759,Z1759⟩,(R Z2837 u103 103),(R (R Z4483 u39 39) u103 103)⟩,⟨⟨Z927,(R (R Z5486 u39 39) u103 103),Z927,Z927⟩,⟨(R Z2183 u108 108),(R (R (R Z6026 u4 4) u64 64) u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3037,Z5089⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5600 u39 39) u103 103),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2421 109),(R (R Z6809 u4 4) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3304,Z5197⟩,⟨⟨(R u93 Z1494 93),Z5720,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2649,Z3763,(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨Z550,Z5408,Z550,Z550⟩,⟨Z1815,Z5842,Z1815,Z1815⟩,Z2877,Z4563⟩,⟨⟨Z986,Z5508,Z986,Z986⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6552,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3080,Z5125⟩,⟨⟨Z1351,(R (R Z5630 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u113 Z2514 113),(R (R (R Z6855 u4 4) u64 64) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3455,Z5219⟩,⟨⟨(R u93 Z1532 93),Z5740,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2676,Z3854,Z5309⟩⟩,⟨⟨⟨(R u109 (R u93 Z663 93) 109),Z5440,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5863,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,Z2969,(R (R Z4643 u39 39) u103 103)⟩,⟨⟨(R u93 Z1083 93),Z5540,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2315 109),(R (R (R Z6735 u4 4) u68 68) u71 71),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3180 u64 64),Z5155⟩,⟨⟨(R Z1410 u92 92),(R (R Z5664 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2549 113),(R Z6954 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3536,(R (R Z5239 u39 39) u103 103)⟩,⟨⟨(R u93 Z1580 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2762,Z4138,Z5341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1593 93),Z5776,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2771,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R Z722 u70 70),Z5451,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1924,Z5870,Z1924,Z1924⟩,Z2976,Z4663⟩,⟨⟨(R Z1117 u24 24),Z5549,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2320 109),(R (R (R Z6743 u4 4) u68 68) u71 71),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3206,(R (R Z5166 u39 39) u103 103)⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5680 u39 39) u103 103),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2554 113),(R (R Z7249 u10 10) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3617,(R (R Z5250 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1712,Z5813,Z1712,Z1712⟩,Z2802,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5467,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R (R Z6000 u4 4) u68 68) u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3018,Z5074⟩,⟨⟨(R Z1200 u71 71),Z5577,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u109 Z2365 109),(R (R (R (R Z6778 u4 4) u11 11) u64 64) u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3291,Z5183⟩,⟨⟨(R u29 Z1483 29),Z5706,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2604 113),(R Z7847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3691,Z5276⟩⟩,⟨⟨⟨Z491,(R (R Z5396 u39 39) u103 103),Z491,Z491⟩,⟨Z1765,(R (R Z5831 u39 39) u103 103),Z1765,Z1765⟩,Z2843,(R (R Z4523 u39 39) u103 103)⟩,⟨⟨Z934,Z5494,Z934,Z934⟩,⟨(R Z2188 u108 108),(R (R Z6100 u64 64) u70 70),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3046,Z5097⟩,⟨⟨Z1254,(R (R Z5609 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u80 Z2477 80),(R (R Z6815 u4 4) u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3312,Z5206⟩,⟨⟨(R u29 Z1502 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2659,Z3794,Z5296⟩⟩,⟨⟨⟨Z557,Z5416,Z557,Z557⟩,⟨Z1821,Z5850,Z1821,Z1821⟩,(R u49 Z2895 49),(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R u28 Z1004 28),(R (R Z5524 u39 39) u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u44 Z2253 44),Z6656,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R (R Z3101 u92 92) u108 108),Z5135⟩,⟨⟨(R Z1356 u92 92),Z5644,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2521 113),(R (R Z6870 u4 4) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465,Z5225⟩,⟨⟨Z1552,Z5748,Z1552,Z1552⟩,(R u113 Z2708 113),Z3873,Z5316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5358,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1606,Z5785,Z1606,Z1606⟩,Z2777,Z4186⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5455,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1943,(R (R (R Z5960 u4 4) u68 68) u71 71),Z1943,Z1943⟩,Z2983,Z4687⟩,⟨⟨Z1128,(R (R Z5559 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u109 Z2325 109),(R (R (R Z6750 u4 4) u10 10) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3211,(R (R Z5170 u39 39) u103 103)⟩,⟨⟨(R u28 Z1424 28),(R (R Z5684 u39 39) u103 103),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2558 113),(R Z7278 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633,Z5256⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5378,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1737,(R (R Z5819 u39 39) u103 103),Z1737,Z1737⟩,Z2818,Z4455⟩,⟨⟨Z894,Z5476,Z894,Z894⟩,⟨(R u109 Z2115 109),(R (R Z6012 u4 4) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3029,(R (R Z5080 u39 39) u103 103)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5587,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u45 Z2386 45),(R (R Z6800 u4 4) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3295,Z5188⟩,⟨⟨(R u93 Z1487 93),Z5711,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2614 113),Z3739,Z5284⟩⟩,⟨⟨⟨Z503,Z5400,Z503,Z503⟩,⟨Z1789,(R (R Z5835 u39 39) u103 103),Z1789,Z1789⟩,(R (R Z2864 u24 24) u64 64),Z4543⟩,⟨⟨Z960,Z5498,Z960,Z960⟩,⟨(R Z2236 u108 108),(R (R Z6172 u10 10) u11 11),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u44 Z3055 44),(R (R Z5107 u39 39) u103 103)⟩,⟨⟨(R u93 Z1293 93),Z5616,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3335,Z5210⟩,⟨⟨(R u29 Z1507 29),Z5732,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2665,Z3829,Z5302⟩⟩,⟨⟨⟨(R Z561 u76 76),Z5425,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u44 Z1829 44),Z5854,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2934 113),(R (R Z4630 u39 39) u103 103)⟩,⟨⟨(R u88 Z1028 88),Z5533,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R (R (R Z6714 u4 4) u10 10) u68 68) u70 70),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,(R u45 (R u29 Z3115 29) 45),Z5141⟩,⟨⟨(R u28 Z1369 28),Z5653,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2525 49),(R (R (R Z6877 u4 4) u64 64) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493,Z5229⟩,⟨⟨(R u29 Z1556 29),Z5757,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2720 113),Z3878,Z5322⟩⟩⟩,⟨⟨⟨⟨Z35,Z5363,Z35,Z35⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5791 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2781,(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5459,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1971 u104 104),(R (R (R Z5968 u4 4) u11 11) u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2987,Z5058⟩,⟨⟨Z1139,(R (R Z5563 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u109 Z2357 109),(R (R (R Z6759 u4 4) u10 10) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3242,Z5175⟩,⟨⟨(R u28 (R u12 Z1429 12) 28),Z5690,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u49 Z2586 49),(R Z7560 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3642,Z5262⟩⟩,⟨⟨⟨Z267,Z5383,Z267,Z267⟩,⟨Z1755,(R (R Z5823 u39 39) u103 103),Z1755,Z1755⟩,(R Z2834 u103 103),Z4467⟩,⟨⟨Z920,(R (R Z5483 u39 39) u103 103),Z920,Z920⟩,⟨Z2136,(R (R Z6020 u4 4) u68 68),Z2136,Z2136⟩,Z3033,Z5086⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5595,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 Z2409 109),(R (R Z6804 u4 4) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3301,Z5194⟩,⟨⟨(R u93 Z1491 93),Z5716,(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2628,Z3759,(R (R Z5288 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z507 u76 76),Z5405,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1811,Z5839,Z1811,Z1811⟩,(R u88 Z2870 88),Z4551⟩,⟨⟨Z980,Z5502,Z980,Z980⟩,⟨(R Z2240 u108 108),Z6432,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u44 (R u28 Z3068 28) 44),Z5114⟩,⟨⟨Z1341,(R (R Z5627 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u113 Z2510 113),(R (R Z6850 u4 4) u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3385,Z5216⟩,⟨⟨(R u93 Z1527 93),Z5737,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2672,Z3847,Z5306⟩⟩,⟨⟨⟨(R u45 (R u29 Z634 29) 45),Z5433,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1847,Z5859,Z1847,Z1847⟩,Z2958,(R (R Z4638 u39 39) u103 103)⟩,⟨⟨(R u93 Z1076 93),Z5537,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R (R (R Z6730 u4 4) u64 64) u68 68) u70 70),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,(R u109 (R u93 Z3150 93) 109),Z5147⟩,⟨⟨(R Z1407 u92 92),Z5658,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2530 49),(R (R (R Z6882 u4 4) u64 64) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505,Z5233⟩,⟨⟨(R u29 Z1567 29),(R (R Z5763 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2749,Z3882,(R (R Z5332 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5368,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5795 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2785,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5463,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5990 u4 4) u68 68),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,Z2991,Z5068⟩,⟨⟨(R Z1170 u24 24),Z5571,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2361 109),(R (R (R (R Z6763 u4 4) u10 10) u64 64) u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3259,Z5179⟩,⟨⟨(R u29 Z1468 29),Z5697,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2590 49),(R Z7740 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649,(R (R Z5269 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R Z5392 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1760,(R (R Z5827 u39 39) u103 103),Z1760,Z1760⟩,(R Z2838 u103 103),Z4502⟩,⟨⟨Z929,(R (R Z5487 u39 39) u103 103),Z929,Z929⟩,⟨(R Z2184 u108 108),(R (R Z6032 u70 70) u71 71),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3038,Z5090⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5601,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 Z2424 109),(R (R (R Z6810 u4 4) u68 68) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3305,(R (R Z5200 u39 39) u103 103)⟩,⟨⟨(R u93 Z1495 93),Z5722,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2650,Z3764,Z5292⟩⟩,⟨⟨⟨Z551,Z5409,Z551,Z551⟩,⟨(R Z1817 u103 103),Z5843,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u88 Z2879 88),Z4575⟩,⟨⟨Z989,(R (R Z5513 u39 39) u103 103),Z989,Z989⟩,⟨(R u44 Z2247 44),Z6556,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3083,Z5127⟩,⟨⟨Z1352,(R (R Z5631 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u113 Z2515 113),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3456,Z5220⟩,⟨⟨(R u93 Z1533 93),Z5742,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2677,Z3855,Z5310⟩⟩,⟨⟨⟨(R u109 (R u93 Z664 93) 109),Z5441,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5864,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,Z2970,(R (R Z4646 u39 39) u103 103)⟩,⟨⟨(R u93 Z1088 93),Z5541,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6738 u4 4) u68 68) u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨(R Z1411 u92 92),(R (R Z5672 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2550 113),(R (R (R Z7060 u11 11) u71 71) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589,Z5243⟩,⟨⟨(R u93 Z1583 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2763,Z4143,Z5342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1594 93),Z5778,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2772,Z4163⟩,⟨⟨Z724,Z5452,Z724,Z724⟩,⟨Z1936,Z5871,Z1936,Z1936⟩,Z2978,Z4667⟩,⟨⟨(R Z1119 u24 24),Z5550,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2321 109),(R (R (R Z6744 u4 4) u68 68) u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3207,(R (R Z5167 u39 39) u103 103)⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5681 u39 39) u103 103),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2555 113),(R Z7252 u10 10),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618,Z5252⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5374 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1734,Z5816,Z1734,Z1734⟩,Z2805,(R (R Z4439 u39 39) u103 103)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5468,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z6006 u4 4) u68 68),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3023,Z5075⟩,⟨⟨(R u88 Z1228 88),Z5578,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2382,(R (R Z6793 u4 4) u68 68),Z2382,Z2382⟩,Z3292,Z5184⟩,⟨⟨(R u93 Z1484 93),Z5707,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2605 113),Z3694,(R (R Z5277 u39 39) u103 103)⟩⟩,⟨⟨⟨Z492,Z5397,Z492,Z492⟩,⟨(R Z1786 u39 39),(R (R Z5832 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2846,Z4526⟩,⟨⟨Z936,Z5495,Z936,Z936⟩,⟨Z2189,(R Z6132 u71 71),Z2189,Z2189⟩,Z3049,Z5098⟩,⟨⟨(R u93 Z1281 93),Z5610,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6816 u4 4) u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3314,Z5207⟩,⟨⟨(R u29 Z1503 29),(R (R Z5729 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2660,Z3823,Z5297⟩⟩,⟨⟨⟨Z558,Z5417,Z558,Z558⟩,⟨(R u44 Z1823 44),Z5851,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2921 113),Z4607⟩,⟨⟨(R u88 Z1016 88),Z5526,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6672 u64 64),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,(R (R Z3102 u92 92) u108 108),Z5137⟩,⟨⟨(R Z1357 u92 92),Z5650,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2522,(R (R (R Z6873 u4 4) u64 64) u68 68),Z2522,Z2522⟩,Z3467,Z5226⟩,⟨⟨Z1553,Z5749,Z1553,Z1553⟩,(R u113 Z2713 113),Z3874,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5787,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2778,Z4187⟩,⟨⟨(R u80 Z807 80),(R (R Z5456 u39 39) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1948 u46 46),(R (R (R Z5962 u4 4) u10 10) u68 68),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2984,Z4723⟩,⟨⟨(R u88 Z1132 88),(R (R Z5560 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2326 109),(R (R (R Z6751 u4 4) u10 10) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3233 u64 64),(R (R Z5171 u39 39) u103 103)⟩,⟨⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5685 u39 39) u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨Z2575,(R (R Z7291 u10 10) u64 64),Z2575,Z2575⟩,Z3635,Z5257⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5380,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1749,(R (R Z5820 u39 39) u103 103),Z1749,Z1749⟩,Z2822,Z4462⟩,⟨⟨Z905,Z5480,Z905,Z905⟩,⟨(R u109 Z2116 109),(R (R Z6014 u4 4) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3030,Z5081⟩,⟨⟨(R u88 Z1234 88),Z5588,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u45 Z2394 45),(R (R Z6801 u4 4) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3296,Z5189⟩,⟨⟨(R u93 Z1488 93),Z5713,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2615 113),Z3741,(R (R Z5285 u39 39) u103 103)⟩⟩,⟨⟨⟨Z504,Z5401,Z504,Z504⟩,⟨Z1799,(R (R Z5836 u39 39) u103 103),Z1799,Z1799⟩,(R (R Z2865 u24 24) u64 64),Z4546⟩,⟨⟨Z967,Z5499,Z967,Z967⟩,⟨(R Z2237 u108 108),(R (R Z6231 u10 10) u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u28 Z3061 28),Z5109⟩,⟨⟨Z1304,(R (R Z5617 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u113 Z2506 113),(R (R Z6842 u4 4) u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337,Z5213⟩,⟨⟨(R u29 Z1508 29),Z5733,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2668,Z3830,Z5303⟩⟩,⟨⟨⟨(R Z562 u76 76),Z5426,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1830,Z5855,Z1830,Z1830⟩,(R u113 Z2939 113),(R (R Z4631 u39 39) u103 103)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z5534 u39 39) u103 103),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R (R Z6717 u4 4) u68 68) u70 70),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,(R u45 (R u29 Z3121 29) 45),Z5142⟩,⟨⟨Z1402,(R (R Z5655 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u49 Z2526 49),(R (R Z6878 u4 4) u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495,Z5230⟩,⟨⟨(R u29 Z1557 29),Z5759,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2731,Z3879,Z5324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5365 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5792 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2782,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5460,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5974 u4 4) u68 68),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z2988,Z5059⟩,⟨⟨(R Z1146 u70 70),(R (R Z5564 u39 39) u103 103),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2358 109),(R (R (R Z6760 u4 4) u10 10) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3244,Z5176⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),Z5692,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2587 49),(R Z7563 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3644,Z5263⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5385,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1756,(R (R Z5824 u39 39) u103 103),Z1756,Z1756⟩,Z2835,Z4470⟩,⟨⟨Z924,(R (R Z5484 u39 39) u103 103),Z924,Z924⟩,⟨(R u44 Z2150 44),(R (R Z6022 u4 4) u68 68),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3034,Z5087⟩,⟨⟨(R u88 Z1240 88),Z5596,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2411 109),(R (R (R Z6805 u4 4) u64 64) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3302,Z5195⟩,⟨⟨(R u93 Z1492 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2646,Z3761,(R (R Z5289 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z508 u76 76),Z5406,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1812 u103 103),Z5840,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u88 Z2873 88),(R (R Z4559 u39 39) u103 103)⟩,⟨⟨Z984,Z5504,Z984,Z984⟩,⟨(R u44 Z2244 44),(R Z6540 u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u44 (R u28 Z3072 28) 44),Z5116⟩,⟨⟨Z1342,(R (R Z5628 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u113 Z2511 113),(R (R Z6851 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451,Z5217⟩,⟨⟨(R u93 Z1530 93),Z5738,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2674,Z3850,Z5307⟩⟩,⟨⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5435 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5860,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2959,(R (R Z4639 u39 39) u103 103)⟩,⟨⟨(R u93 Z1077 93),Z5538,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2313 109),(R (R (R (R Z6731 u4 4) u10 10) u68 68) u71 71),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z5149 u39 39) u103 103)⟩,⟨⟨(R Z1408 u92 92),Z5659,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2531 49),(R (R Z6907 u10 10) u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3528,Z5234⟩,⟨⟨(R u29 Z1568 29),(R (R Z5764 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2750,Z3885,Z5334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5369,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5798,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2786,(R (R Z4390 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5464,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2041,(R (R Z5992 u4 4) u68 68),Z2041,Z2041⟩,Z2993,Z5070⟩,⟨⟨(R u88 Z1178 88),Z5573,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 Z2362 109),(R (R (R Z6766 u4 4) u11 11) u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3260,Z5180⟩,⟨⟨(R u29 Z1473 29),Z5698,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2591 49),(R Z7762 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3675,Z5271⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R Z5393 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1761,(R (R Z5828 u39 39) u103 103),Z1761,Z1761⟩,(R Z2839 u103 103),Z4503⟩,⟨⟨Z931,Z5488,Z931,Z931⟩,⟨(R Z2185 u108 108),(R Z6064 u70 70),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3042,Z5093⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5605,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2435,(R (R Z6812 u4 4) u68 68),Z2435,Z2435⟩,Z3306,Z5203⟩,⟨⟨(R u93 Z1498 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2652,Z3767,Z5293⟩⟩,⟨⟨⟨Z554,Z5410,Z554,Z554⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,(R u88 Z2881 88),Z4583⟩,⟨⟨(R u28 Z991 28),Z5515,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6564,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3089,(R (R Z5130 u39 39) u103 103)⟩,⟨⟨Z1353,Z5640,Z1353,Z1353⟩,⟨(R u113 Z2516 113),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3458,Z5221⟩,⟨⟨(R u93 Z1534 93),Z5744,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2679,Z3856,Z5311⟩⟩,⟨⟨⟨Z671,Z5442,Z671,Z671⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z5865,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,Z2972,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z1091,(R (R Z5543 u39 39) u103 103),Z1091,Z1091⟩,⟨(R u109 Z2317 109),(R (R (R Z6739 u4 4) u68 68) u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3182 u46 46) u64 64),Z5161⟩,⟨⟨(R u28 Z1414 28),Z5675,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2551 113),(R (R Z7064 u11 11) u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3596,Z5244⟩,⟨⟨(R u93 Z1590 93),Z5770,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2768,Z4146,Z5346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5354,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1595 93),Z5781,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2774,Z4179⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z5453,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1937,(R (R (R Z5956 u4 4) u68 68) u70 70),Z1937,Z1937⟩,Z2979,Z4671⟩,⟨⟨(R u88 Z1122 88),(R (R Z5551 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2322 109),(R (R (R (R Z6747 u4 4) u64 64) u68 68) u71 71),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3208,(R (R Z5168 u39 39) u103 103)⟩,⟨⟨(R u28 Z1422 28),(R (R Z5682 u39 39) u103 103),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2556 113),(R Z7260 u10 10),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619,Z5253⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5375,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1735,(R (R Z5817 u39 39) u103 103),Z1735,Z1735⟩,(R Z2810 u39 39),Z4442⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5471,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6008 u4 4) u68 68),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3026,Z5076⟩,⟨⟨(R u88 Z1229 88),Z5579,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z2383 45),(R (R Z6797 u4 4) u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3293,Z5185⟩,⟨⟨(R u93 Z1485 93),Z5708,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2612 113),Z3733,Z5280⟩⟩,⟨⟨⟨Z495,Z5398,Z495,Z495⟩,⟨(R Z1787 u39 39),(R (R Z5833 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2852,Z4530⟩,⟨⟨Z941,Z5496,Z941,Z941⟩,⟨(R u44 Z2197 44),(R (R Z6168 u64 64) u71 71),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3051,Z5100⟩,⟨⟨(R u93 Z1286 93),Z5611,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6817 u4 4) u64 64) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3315,Z5208⟩,⟨⟨(R u29 Z1504 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2662,Z3824,Z5299⟩⟩,⟨⟨⟨(R Z559 u76 76),Z5420,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1824,Z5852,Z1824,Z1824⟩,(R u113 Z2928 113),(R (R Z4623 u39 39) u103 103)⟩,⟨⟨Z1019,Z5527,Z1019,Z1019⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6680,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,(R (R Z3103 u92 92) u108 108),Z5138⟩,⟨⟨(R Z1359 u92 92),Z5651,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2523 49),(R (R Z6874 u4 4) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489,(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R u29 Z1554 29),Z5751,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2714 113),Z3875,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5360,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5789 u39 39) u103 103),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2779,Z4202⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5457,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1956,(R (R (R Z5964 u4 4) u10 10) u68 68),Z1956,Z1956⟩,Z2985,Z4727⟩,⟨⟨(R u88 Z1134 88),(R (R Z5561 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2328 109),(R (R (R Z6754 u4 4) u10 10) u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3234 u64 64),Z5172⟩,⟨⟨(R u28 Z1426 28),(R (R Z5686 u39 39) u103 103),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2578 49),(R (R Z7391 u11 11) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3637,(R (R Z5260 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5381,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1750,(R (R Z5821 u39 39) u103 103),Z1750,Z1750⟩,Z2828,Z4463⟩,⟨⟨Z906,(R (R Z5481 u39 39) u103 103),Z906,Z906⟩,⟨(R u109 Z2121 109),(R (R Z6016 u4 4) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3031,Z5082⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5590 u39 39) u103 103),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u45 Z2395 45),(R (R Z6802 u4 4) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3297,Z5192⟩,⟨⟨(R u93 Z1489 93),Z5714,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2616 113),Z3756,(R (R Z5286 u39 39) u103 103)⟩⟩,⟨⟨⟨Z505,Z5403,Z505,Z505⟩,⟨Z1800,(R (R Z5837 u39 39) u103 103),Z1800,Z1800⟩,Z2867,Z4547⟩,⟨⟨Z970,Z5500,Z970,Z970⟩,⟨(R Z2238 u108 108),Z6412,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u44 (R u28 Z3062 28) 44),Z5110⟩,⟨⟨Z1307,(R (R Z5625 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u113 Z2507 113),(R (R (R Z6847 u4 4) u64 64) u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339,(R (R Z5214 u39 39) u103 103)⟩,⟨⟨(R u29 Z1509 29),Z5734,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2669,Z3843,Z5304⟩⟩,⟨⟨⟨(R Z563 u76 76),Z5429,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u44 Z1832 44),Z5857,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2942,(R (R Z4634 u39 39) u103 103)⟩,⟨⟨(R u29 Z1044 29),Z5535,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R (R (R Z6723 u4 4) u68 68) u70 70) u104 104),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,(R u109 (R u93 Z3141 93) 109),Z5143⟩,⟨⟨Z1405,Z5656,Z1405,Z1405⟩,⟨(R u49 Z2527 49),(R (R Z6879 u4 4) u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498,Z5231⟩,⟨⟨(R u29 Z1565 29),(R (R Z5761 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2734,Z3880,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5366,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5793 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2783,(R (R Z4282 u39 39) u103 103)⟩,⟨⟨(R u80 Z819 80),Z5461,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5978 u4 4) u68 68),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,Z2989,Z5060⟩,⟨⟨Z1148,(R (R Z5565 u39 39) u103 103),Z1148,Z1148⟩,⟨(R u109 Z2359 109),(R (R (R Z6761 u4 4) u10 10) u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3246,Z5177⟩,⟨⟨(R u28 (R u12 Z1432 12) 28),Z5694,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u49 Z2588 49),Z7601,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3645,Z5264⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5387,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1757,(R (R Z5825 u39 39) u103 103),Z1757,Z1757⟩,(R Z2836 u103 103),(R (R Z4482 u39 39) u103 103)⟩,⟨⟨Z926,(R (R Z5485 u39 39) u103 103),Z926,Z926⟩,⟨Z2182,(R (R Z6024 u4 4) u68 68),Z2182,Z2182⟩,Z3035,Z5088⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5598,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z2420 109),(R (R Z6808 u4 4) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3303,Z5196⟩,⟨⟨(R u93 Z1493 93),Z5718,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2647,Z3762,(R (R Z5290 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z511 u76 76),Z5407,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1814 u103 103),Z5841,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u88 Z2875 88),(R (R Z4560 u39 39) u103 103)⟩,⟨⟨Z985,Z5505,Z985,Z985⟩,⟨(R u44 Z2245 44),Z6548,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3079,(R (R Z5119 u39 39) u103 103)⟩,⟨⟨Z1350,(R (R Z5629 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u113 Z2512 113),(R (R Z6852 u4 4) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452,Z5218⟩,⟨⟨(R u93 Z1531 93),Z5739,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2675,Z3852,Z5308⟩⟩,⟨⟨⟨(R u109 (R u93 Z660 93) 109),Z5437,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5861,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,Z2965,(R (R Z4642 u39 39) u103 103)⟩,⟨⟨(R u93 Z1082 93),Z5539,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2314 109),(R (R (R Z6734 u4 4) u68 68) u71 71),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3158,Z5153⟩,⟨⟨(R Z1409 u92 92),Z5660,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2532 49),(R (R (R Z6909 u10 10) u70 70) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3531,Z5236⟩,⟨⟨(R u29 Z1569 29),(R (R Z5765 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2754,Z3886,Z5335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5370,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5807,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2787,Z4422⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5465 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2044,(R (R Z5994 u4 4) u68 68),Z2044,Z2044⟩,Z2997,Z5071⟩,⟨⟨(R u88 Z1181 88),Z5574,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2363 109),(R (R (R Z6774 u4 4) u11 11) u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3261,Z5181⟩,⟨⟨(R u29 Z1474 29),Z5700,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2602 113),(R Z7790 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3689,Z5273⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z5394 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1762,(R (R Z5829 u39 39) u103 103),Z1762,Z1762⟩,Z2840,(R (R Z4521 u39 39) u103 103)⟩,⟨⟨Z932,Z5489,Z932,Z932⟩,⟨(R Z2186 u108 108),(R Z6080 u70 70),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3043,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5607,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6813 u4 4) u68 68),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3307,Z5204⟩,⟨⟨(R u93 Z1499 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2653,Z3771,Z5294⟩⟩,⟨⟨⟨Z555,Z5413,Z555,Z555⟩,⟨Z1819,Z5846,Z1819,Z1819⟩,(R u88 Z2884 88),(R (R Z4590 u39 39) u103 103)⟩,⟨⟨Z993,Z5518,Z993,Z993⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6567 u64 64),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R Z3099 u108 108),Z5132⟩,⟨⟨(R Z1354 u92 92),Z5642,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z6862 u4 4) u64 64) u68 68) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3460,Z5223⟩,⟨⟨(R u93 Z1535 93),Z5746,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2680,Z3866,Z5312⟩⟩,⟨⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),(R (R Z5446 u39 39) u103 103),(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,⟨(R u109 Z1905 109),Z5866,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2973,Z4651⟩,⟨⟨Z1095,Z5545,Z1095,Z1095⟩,⟨(R u109 Z2318 109),(R (R (R (R Z6740 u4 4) u68 68) u71 71) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3195,Z5163⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),Z5677,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2552 113),(R (R Z7094 u64 64) u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614,Z5245⟩,⟨⟨(R u93 Z1591 93),Z5771,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2769,Z4147,Z5347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19301 ok19301)
