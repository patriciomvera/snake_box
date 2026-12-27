import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s29751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666974236) (lf 891820485338775620) (lf 57349)) (node (lf 1279055281468375052) (lf 98966515908636) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986815079) (lf 138004547928172) (lf 7986815079) (lf 7986815079))) (node (node (lf 40134926082057) (lf 1135023667417153620) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 105563719991326) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 137997836550152) (lf 112713432342661) (lf 112713432342661)) (node (lf 1657385142991847472) (lf 6051171644292049518604) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 87420906365063) (lf 109960827043856) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957880799342247591950) (lf 1008916274136809512) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 1130534358286712852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3522833) (lf 108861718052886) (lf 3522833) (lf 3522833))) (node (node (lf 99516339658901) (lf 7379508360984463310872) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 8264961095818015064110) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 137999850324006) (lf 1810635) (lf 1810635)) (node (lf 3490125) (lf 129756331606096) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 100059182333987) (lf 8781713142954398154832) (lf 1597587)) (node (lf 303139) (lf 9298077833243826683932) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 112163608428616) (lf 12685058221) (lf 12685058221)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803498022609030) (lf 7379409277394614468624) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154485291) (lf 139648580960286) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 698140415009931276) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13798732086116386258998) (lf 7674584201973245181964) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 44531361898505) (lf 9372080975723843518480) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 1144031961552699432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724066449) (lf 16845668388) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227941) (lf 936831192845123606) (lf 3227941) (lf 3227941))) (node (node (lf 30238650343447) (lf 9371810764144247308312) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 7896161322331974303790) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832738461) (lf 138000521412656) (lf 14832738461) (lf 14832738461)) (node (lf 3342691) (lf 8781442902787499622436) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 819754092724666420) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 918821190502776862) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 9371909871923351961676) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 7674593206973476683784) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81000834017446539126980612) (lf 6420241635954756255760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90671650296583557193433100) (lf 963864884028997672) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 110514274869385) (lf 137998105477132) (lf 110514274869385) (lf 110514274869385)) (node (lf 2089213) (lf 6125057700878335901710) (lf 2089213) (lf 2089213))) (node (node (lf 97316510998665) (lf 8264852997332330070040) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737416605713) (lf 7527091331768779194412) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135043605) (lf 16846258284) (lf 64327135043605) (lf 64327135043605)) (node (lf 3506477) (lf 11140923430) (lf 3506477) (lf 3506477))) (node (node (lf 118208171532435) (lf 8265105198911463276568) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 8265060178308352278580) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 107762542248004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211639) (lf 1062940778772758566) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4764917767) (lf 13691805772) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120685952352403462) (lf 95668115193886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 9298167936022699835476) (lf 12953575601) (lf 12953575601)) (node (lf 1144045712696983726) (lf 7674728314962298044424) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552966797) (lf 98965710602256) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 1135006070465789992) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130534357884059662) (lf 59928820162573) (lf 59928820162573)) (node (lf 3350935) (lf 9932963860) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 15101255893) (lf 137999716089892) (lf 15101255893) (lf 15101255893)) (node (lf 3440961) (lf 15838576696) (lf 3440961) (lf 3440961))) (node (node (lf 31337759285257) (lf 10469310492) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414164371881738282) (lf 8265042165009354391606) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7315726437) (lf 108862053990470) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 936845486496284720) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307490923020316) (lf 8707800059272789360708) (lf 77978150488493595035746308)) (node (lf 846763051944411276) (lf 8264961085922410414108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575901) (lf 116561118134336) (lf 4362575901) (lf 4362575901)) (node (lf 7449927719) (lf 16845291636) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869319544422404) (lf 6346364587667236257808) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 109961766567966) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747289221) (lf 1130512367248523272) (lf 117111747289221) (lf 117111747289221)) (node (lf 137455262646450) (lf 96766418878476) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 96217938911367) (lf 8265060158517142978576) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 954875276826345512) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 738675561106538518) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3277079) (lf 10067296278) (lf 3277079) (lf 3277079))) (node (node (lf 99516339626117) (lf 9371756720948718764056) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 105564793733166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2056403) (lf 1130511270421233712) (lf 2056403) (lf 2056403)) (node (lf 3424597) (lf 15838576744) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 112163272884264) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 123155772080156) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 138551887888456) (lf 16980091053) (lf 16980091053)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 9371657637358869921808) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 9298122870339612098590) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 747682759690207244) (lf 44535120453701) (lf 44535120453701)) (node (lf 2089211) (lf 82472901722126) (lf 2089211) (lf 2089211))) (node (node (lf 44533509398541) (lf 7379400274593406222360) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622125) (lf 6641611587432091074604) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229187940496) (lf 16845766704) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211559) (lf 107763145932836) (lf 3211559) (lf 3211559))) (node (node (lf 47832447049751) (lf 112160387203096) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 9371954891426951331886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1040481) (lf 114359611818040) (lf 1040481) (lf 1040481)) (node (lf 3309929) (lf 1062939679261130788) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 900827140072210486) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049378) (lf 1134993975837786142) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292319) (lf 117661971955796) (lf 12819292319) (lf 12819292319)) (node (lf 1135037413930598572) (lf 7231916385199915925512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049483) (lf 94567664025616) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 819750793317302312) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 10403037198) (lf 14027399365) (lf 14027399365)) (node (lf 2072801) (lf 738668411193950222) (lf 2072801) (lf 2072801))) (node (node (lf 792713258540826760) (lf 783709901133512728) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477609) (lf 9297978762848117375020) (lf 4362477609) (lf 4362477609)) (node (lf 1531287650685190164) (lf 1269878) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3391797) (lf 107763951239216) (lf 3391797) (lf 3391797))) (node (node (lf 118209782210711) (lf 9372080980121890029592) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 123157382692916) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 1130534361507938372) (lf 1876163) (lf 1876163)) (node (lf 3342711) (lf 8781713119864653971494) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208302727) (lf 1008918479804039244) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981531652258) (lf 9371729702649489375262) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581699) (lf 9372081014206750490710) (lf 581699) (lf 581699)) (node (lf 7449976937) (lf 7674737322161552801800) (lf 7449976937) (lf 7449976937))) (node (node (lf 7527046286980976582794) (lf 7379517363785671557136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 12214255656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 738675560972320788) (lf 114912724082885) (lf 114912724082885)) (node (lf 3178761) (lf 738671709728833556) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 9297933715856727310360) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 137999849816102) (lf 1761481) (lf 1761481)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))) (node (node (lf 1261038683667218440) (lf 1144000075715117084) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548443) (lf 9371864823832450269238) (lf 1548443) (lf 1548443)) (node (lf 7852630117) (lf 1130533262801600592) (lf 7852630117) (lf 7852630117)) (node (lf 774708755769425936) (lf 936845487435808816) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1597573) (lf 107212987236382) (lf 936857581124190278) (lf 1597573)) (node (lf 8117414155484147122316) (lf 9371810766343270563868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107765) (lf 139650862661696) (lf 8389107765) (lf 8389107765)) (node (lf 16040911047) (lf 6493893499862860808200) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 9297843639466133225488) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061833) (lf 7822338308443889827870) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 137997836943368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727329169461) (lf 9396092940) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 783713206245908618) (lf 117657408552976) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403519221927) (lf 14362001448) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223437) (lf 891797948437413910) (lf 6510223437) (lf 6510223437)) (node (lf 3391773) (lf 792716001547780118) (lf 3391773) (lf 3391773))) (node (node (lf 6641530511650192507012) (lf 9371765728147973521432) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846776247694688404) (lf 8265042160611307880494) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1126020867216195738) (lf 1130517867491098672) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3440993) (lf 15838658668) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 117660831105064) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 116561923440716) (lf 4362592303) (lf 4362592303)) (node (lf 8389500973) (lf 130851011411976) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 864770297587630096) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 9372080983420424912926) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 891797947766325260) (lf 44535120453641) (lf 44535120453641)) (node (lf 1711436585663037500) (lf 91268994875406) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10035389090457605750792) (lf 9371648634557661675544) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189333009) (lf 8264925065921484406828) (lf 26941189333009) (lf 26941189333009)) (node (lf 1008921229187940496) (lf 16845930564) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3457321) (lf 129753378816036) (lf 3457321) (lf 3457321))) (node (node (lf 100615582834835) (lf 9371864807339775852568) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 9297978767246163886132) (lf 100617327796375) (lf 100617327796375)) (node (lf 1040415) (lf 138004547862584) (lf 1040415) (lf 1040415)) (node (lf 3457393) (lf 1062939679261524004) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 918841539252813888) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 94568603549726) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 123159664394326) (lf 17114325151) (lf 17114325151)) (node (lf 1135037413527748780) (lf 8707655911099364409352) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 95117487743109) (lf 9371720687753653223440) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 963865983540641832) (lf 130303739125925) (lf 130303739125925)) (node (lf 936859236700815496) (lf 792718756098211854) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654889996480) (lf 792711607662018574) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 936845489248256136) (lf 900803493189976088) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526737) (lf 9298023798844391161900) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295802005) (lf 1130500274499485732) (lf 14295802005) (lf 14295802005)) (node (lf 3211577) (lf 129754184122416) (lf 3211577) (lf 3211577))) (node (node (lf 7896026205551489900690) (lf 8264852999531353325596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339638497305) (lf 8265105214304626065460) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 936857584546742342) (lf 1892547) (lf 1892547)) (node (lf 3375485) (lf 96764003024944) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 8264952079822667284510) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 1130481580922486792) (lf 1728707) (lf 1728707)) (node (lf 7449944113) (lf 8707800026287440527368) (lf 7449944113) (lf 7449944113))) (node (node (lf 25840603766799) (lf 9371765723749927010320) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189316623) (lf 900825483422728232) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 891797948303196180) (lf 130305886871693) (lf 130305886871693)) (node (lf 3178765) (lf 8781541973183208931348) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 7084333434206809341976) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 9371954890327439704108) (lf 16308953267) (lf 16308953267)) (node (lf 1843413) (lf 1130512369261789222) (lf 1843413) (lf 1843413)) (node (lf 3293509) (lf 130855037943876) (lf 3293509) (lf 3293509))) (node (node (lf 10268893321) (lf 8264916049926136627228) (lf 10268893321) (lf 10268893321)) (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 7852564517) (lf 114359612129360) (lf 7852564517) (lf 7852564517)) (node (lf 963849490866397200) (lf 936856480001851448) (lf 963849490866397200) (lf 963849490866397200))))) (node (node (node (node (lf 1597575) (lf 963877533244899358) (lf 108859570847814) (lf 1597575)) (node (lf 855771350710796430) (lf 9371846795140289593372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559221) (lf 9371909865326282195008) (lf 12953559221) (lf 12953559221)) (node (lf 13282128667113555558440) (lf 7231799291609604079624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 684626317392527492) (lf 85771570872336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89462576903014139050622984) (lf 116558836432926) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12027736542807803314182) (lf 137997837041672) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13724936101521842143284) (lf 6125057699778824273932) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9346855575561) (lf 8265096187314162008080) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971407) (lf 1008922871206674472) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 85222218334230) (lf 53331750363153) (lf 53331750363153)) (node (lf 3522845) (lf 7674728322658879438870) (lf 3522845) (lf 3522845))) (node (node (lf 7822230220957683957892) (lf 7822284261949826400280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846776247694688404) (lf 117659421818926) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832804045) (lf 1071953478740197424) (lf 14832804045) (lf 14832804045)) (node (lf 3162467) (lf 747687705076613156) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630814725) (lf 1008900885470511148) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 9371954881531346681884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309023) (lf 139651667968076) (lf 4228309023) (lf 4228309023)) (node (lf 139104127639757) (lf 738665112659066888) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957921293) (lf 954842291477217296) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 900814488306286632) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 137998105378828) (lf 57729259970569) (lf 57729259970569)) (node (lf 2089087) (lf 9530310670) (lf 2089087) (lf 2089087))) (node (node (lf 114908697059469) (lf 6641539518842936737816) (lf 114908697059469) (lf 114908697059469)) (node (lf 3288719377) (lf 7896017206044386557996) (lf 3288719377) (lf 3288719377)) (node (lf 16309215443) (lf 16846028880) (lf 16309215443) (lf 16309215443)) (node (lf 3375405) (lf 96768163708966) (lf 3375405) (lf 3375405))) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (node (lf 104465887019158) (lf 109963242962996) (lf 104465887019158) (lf 104465887019158)) (node (lf 1843409) (lf 891820488761327684) (lf 1843409) (lf 1843409)) (node (lf 3228021) (lf 792724800862027814) (lf 3228021) (lf 3228021)))) (node (node (node (lf 4764803079) (lf 13423108168) (lf 4764803079) (lf 4764803079)) (node (lf 56628003266567) (lf 9297933719155262193694) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187619047702584) (lf 139653010145376) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523735087) (lf 74773770469384) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 7379481334988652527632) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 900818886352863272) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 936833944174329870) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3219847) (lf 9932570644) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 1134990677302902808) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 7896125292435443646508) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134471) (lf 891802896575283236) (lf 14430134471) (lf 14430134471)) (node (lf 3522875) (lf 13153894456) (lf 3522875) (lf 3522875))) (node (node (lf 1253401) (lf 810733698323644444) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 105565330604086) (lf 516157) (lf 516157)) (node (lf 1990851) (lf 1130533262130511942) (lf 1990851) (lf 1990851)) (node (lf 3473789) (lf 96764942549040) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 7822239229252087496734) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 738675560167014408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315529777) (lf 1071931485487693832) (lf 7315529777) (lf 7315529777))) (node (node (lf 9961376916589078724614) (lf 8265006115321614434320) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 34637770711055) (lf 1135012667535654952) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 85222084116500) (lf 130306155323533) (lf 130306155323533)) (node (lf 3244303) (lf 91269531746326) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 9297942723055982067736) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864371) (lf 8264952088618760306734) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843353) (lf 137999850209318) (lf 1843353) (lf 1843353)) (node (lf 3227975) (lf 130855172161606) (lf 3227975) (lf 3227975))) (node (node (lf 1302683) (lf 95667980976156) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 8265105215404137693238) (lf 2056371) (lf 2056371)) (node (lf 15369543845) (lf 16845275240) (lf 15369543845) (lf 15369543845)) (node (lf 900827138058944536) (lf 114356189265976) (lf 900827138058944536) (lf 900827138058944536)))))) (node (node (node (node (node (lf 90117) (lf 107212853018652) (lf 8781541999571487998020) (lf 90117)) (node (lf 156134677913620) (lf 8264952078723155656732) (lf 156134677913620) (lf 156134677913620)) (node (lf 1548349) (lf 7822320312737077985344) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 130852286529646) (lf 7047274567) (lf 7047274567))) (node (node (lf 79790579942186610048679940) (lf 1144037461594194016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 7896071241543333707806) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 882790748243132424) (lf 125908377215173) (lf 125908377215173)) (node (lf 1657384043480219696) (lf 666609714423037964) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 96216999387271) (lf 8265042144118633463824) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122169870) (lf 1135017065582231592) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 137998642348052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3277077) (lf 114359276273686) (lf 3277077) (lf 3277077))) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 64324987297813) (lf 9371765740242601426990) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 96767425577008) (lf 2056413) (lf 2056413)) (node (lf 3539277) (lf 130855843250256) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7158066364012550996100) (lf 109962102112296) (lf 1071986461069115496) (lf 7158066364012550996100)) (node (lf 319523) (lf 9371864809538799108124) (lf 319523) (lf 319523)) (node (lf 12685058205) (lf 116561655005256) (lf 12685058205) (lf 12685058205)) (node (lf 16040943819) (lf 96766150443016) (lf 16040943819) (lf 16040943819))) (node (node (lf 900803498022609028) (lf 86871082516496) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7181017131) (lf 8265096195010743402526) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 1130485979237498892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13798700558169410289718) (lf 738667311682322444) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 44533509398543) (lf 702645107438092312) (lf 44533509398543) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 1135030259721961512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 11141341222) (lf 123709085556881) (lf 123709085556881)) (node (lf 3309861) (lf 91270471270436) (lf 3309861) (lf 3309861))) (node (node (lf 47830836387863) (lf 109961363914776) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 8265096203806836424750) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353181) (lf 138001863180344) (lf 16980353181) (lf 16980353181)) (node (lf 3178857) (lf 882795691481956388) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 10603528222) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 9298167931624653324364) (lf 12953575583) (lf 12953575583)) (node (lf 130307497500845) (lf 747672311913824264) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86321394720907) (lf 7084324422609508073488) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651620) (lf 1008900880973791272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399367) (lf 85221547360268) (lf 14027399367) (lf 14027399367)) (node (lf 17114833121) (lf 738668407972724750) (lf 17114833121) (lf 17114833121))) (node (node (lf 114908697043081) (lf 9297870665461944008728) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477613) (lf 100067101294636) (lf 4362477613) (lf 4362477613)) (node (lf 186924762046532) (lf 15973179502) (lf 186924762046532) (lf 186924762046532)) (node (lf 3522861) (lf 130853024677926) (lf 3522861) (lf 3522861))) (node (node (lf 118209782145171) (lf 9298122867041077215256) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 9298077846437966217268) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892581) (lf 138001863475268) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 91267250192422) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 954875284275494988) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 7822203200455068467230) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559217) (lf 9371954912317672259668) (lf 12953559217) (lf 12953559217)) (node (lf 131407344877742) (lf 882780300735184904) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6346382602072256233604) (lf 8264952072126085890064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 1144013269854748712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 137998239711246) (lf 59928551661581) (lf 59928551661581)) (node (lf 3482023) (lf 129752305074196) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 138550008840236) (lf 3691421747) (lf 3691421747)) (node (lf 14430150857) (lf 137999716106276) (lf 14430150857) (lf 14430150857)) (node (lf 3473729) (lf 15972810808) (lf 3473729) (lf 3473729))) (node (node (lf 10330428896601853558792) (lf 954848888546983964) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 112162400469046) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 138001997807686) (lf 7852597349) (lf 7852597349)) (node (lf 684626312694005776) (lf 8707800048277673082928) (lf 684626312694005776) (lf 684626312694005776))))) (node (node (node (node (lf 1106053) (lf 900827138327379996) (lf 936856482552086596) (lf 1106053)) (node (lf 990878240020267148) (lf 7379562406379015110684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389140541) (lf 117660629778496) (lf 8389140541) (lf 8389140541)) (node (lf 7986798663) (lf 5460866824533992112136) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605869320014209030) (lf 7084234350616960499728) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833158153) (lf 8265042151815214858270) (lf 31338833158153) (lf 31338833158153)) (node (lf 125907840311429) (lf 936833943771676680) (lf 125907840311429) (lf 125907840311429)) (node (lf 68727329415221) (lf 9395699724) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6420178585566483398790) (lf 9298077826646756917264) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221931) (lf 1008918473160097832) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 792718756635082774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3408153) (lf 7231862349700968775702) (lf 3408153) (lf 3408153))) (node (node (lf 117108525670533) (lf 7084369463003828371480) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 8265006131814288850990) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728667) (lf 891809493645049904) (lf 1728667) (lf 1728667)) (node (lf 3318163) (lf 15972810856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 1335336) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 16980091037) (lf 139651399532616) (lf 16980091037) (lf 16980091037)) (node (lf 8389501035) (lf 114358336749576) (lf 8389501035) (lf 8389501035))) (node (node (lf 11476770955) (lf 774698303698042896) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 9371909846634584522782) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 792718755963994124) (lf 57729259987013) (lf 57729259987013)) (node (lf 2056435) (lf 6051207674188580175886) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398537) (lf 85772107743256) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189365777) (lf 6715398563727063498796) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912656949392) (lf 1269816) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260711) (lf 108862657576996) (lf 3260711) (lf 3260711))) (node (node (lf 47832446984199) (lf 7896125281440327368728) (lf 47832446984199) (lf 47832446984199)) (node (lf 93694038668630720082395158) (lf 7084369478396991160372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794655) (lf 138002668585016) (lf 794655) (lf 794655)) (node (lf 3285391) (lf 7305793448880598712356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 1144001175226744862) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325175) (lf 123159530176596) (lf 17114325175) (lf 17114325175)) (node (lf 1067481769849749676) (lf 7305703361494888349704) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093899) (lf 7822194185559232315408) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318390292645) (lf 864786790262095912) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 16845488142) (lf 114912455598217) (lf 114912455598217)) (node (lf 2072769) (lf 792711603501269006) (lf 2072769) (lf 2072769))) (node (node (lf 936828446616682632) (lf 810731499300388888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3288670225) (lf 9371765739143089799212) (lf 3288670225) (lf 3288670225)) (node (lf 14295916741) (lf 2056310) (lf 14295916741) (lf 14295916741)) (node (lf 3424565) (lf 108863462883376) (lf 3424565) (lf 3424565))) (node (node (lf 118209782145159) (lf 711654505716105244) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772715033) (lf 138550545711156) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876131) (lf 107762542346308) (lf 1876131) (lf 1876131)) (node (lf 3449251) (lf 882802288551723056) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583015338118) (lf 7527082316872943042590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1614019) (lf 9372081019704308629600) (lf 1614019) (lf 1614019)) (node (lf 7449976913) (lf 891787499989942280) (lf 7449976913) (lf 7449976913))) (node (node (lf 7527046286980775231620) (lf 7527091316375616405520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 954863182198259752) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 1130493676355878932) (lf 114912724082829) (lf 114912724082829)) (node (lf 3211529) (lf 747678905762365460) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 9371720692151699734552) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 8265105209906579554348) (lf 12148170899) (lf 12148170899)) (node (lf 14430052505) (lf 882796796832153638) (lf 14430052505) (lf 14430052505)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205))) (node (node (lf 1261038683667202056) (lf 6420241642551826022428) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056381) (lf 117659958689846) (lf 2056381) (lf 2056381)) (node (lf 7315693637) (lf 1071971070926241872) (lf 7315693637) (lf 7315693637)) (node (lf 774698305241579536) (lf 1062946276331290672) (lf 774698305241579536) (lf 774698305241579536))))) (node (node (node (node (lf 1138823) (lf 10603749406) (lf 8781587036667273412678) (lf 1138823)) (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 7896161332227578953792) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 81372987424776) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432581) (lf 9371630615761105649680) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728186064937) (lf 7896125284738862252062) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 1130533257969762312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13724936101522781798452) (lf 129751768203276) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 783713206245908614) (lf 123154966773776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403519221903) (lf 15033172008) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 1130512368188047382) (lf 53331750395921) (lf 53331750395921)) (node (lf 3440925) (lf 792716005708529686) (lf 3440925) (lf 3440925))) (node (node (lf 7822122132367603810436) (lf 7379562404179991855128) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103366241173668) (lf 112161863598126) (lf 103366241173668) (lf 103366241173668)) (node (lf 15101305037) (lf 96767425970224) (lf 15101305037) (lf 15101305037)) (node (lf 3490145) (lf 15972876398) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 123158389325864) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 9298122869240100470812) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 117661435084876) (lf 4362592287) (lf 4362592287)) (node (lf 7315497005) (lf 9127772168) (lf 7315497005) (lf 7315497005))) (node (node (lf 7453250302387237781643) (lf 900799095143464976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 783720896249823272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1130512367516958732) (lf 57729259986953) (lf 57729259986953)) (node (lf 208915598835772) (lf 96766553096206) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10035389090457605734408) (lf 711652306692849688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288719401) (lf 9371729710346070769708) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 13288824902) (lf 14430150867) (lf 14430150867)) (node (lf 3162411) (lf 130852890460196) (lf 3162411) (lf 3162411))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 9371765743541136310324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 138004682096696) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 90167738957860) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 12885450816) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 7822194193255813709854) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 138552827412566) (lf 1581121) (lf 1581121)) (node (lf 1957999) (lf 882780298319167496) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 6641611572038928285712) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125901) (lf 1008901980485435432) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 882790748645785614) (lf 15772262603) (lf 15772262603)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371))) (node (node (lf 936845489248239752) (lf 10200875032) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783057) (lf 8265042159511796252716) (lf 106114751783057) (lf 106114751783057)) (node (lf 990909030104334484) (lf 90170355810340) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277113) (lf 130853695766576) (lf 3277113) (lf 3277113))) (node (node (lf 7896026202252887867526) (lf 9297870667660967264284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953443865) (lf 9371909858729212428340) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 1130517868967493702) (lf 1892515) (lf 1892515)) (node (lf 3391869) (lf 1062946276330897456) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 9297969747952281223198) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 1130485978969063432) (lf 1613893) (lf 1613893)) (node (lf 7449747505) (lf 8781587002582412951560) (lf 7449747505) (lf 7449747505))) (node (node (lf 25840603750411) (lf 7379562399781945344016) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060967) (lf 918839882200645672) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301381) (lf 1130512368053829652) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195149) (lf 8781587009179482718228) (lf 3195149) (lf 3195149))) (node (node (lf 83418980840614172431630340) (lf 95667712540696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 9372080991117006307372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745097) (lf 936839992360697894) (lf 1745097) (lf 1745097)) (node (lf 3342661) (lf 13154304068) (lf 3342661) (lf 3342661))) (node (node (lf 10268876937) (lf 9297933718055750565916) (lf 10268876937) (lf 10268876937)) (node (lf 2056383) (lf 7896161326730020814902) (lf 2056383) (lf 2056383)) (node (lf 6778560549) (lf 138004547862632) (lf 6778560549) (lf 6778560549)) (node (lf 1008913528579162128) (lf 107759119401016) (lf 1008913528579162128) (lf 1008913528579162128))))) (node (node (node (node (lf 1204363) (lf 94568939094056) (lf 1062963868517335120) (lf 1204363)) (node (lf 87421510402190) (lf 112160655638556) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953559213) (lf 9298167925027583557696) (lf 12953559213) (lf 12953559213)) (node (lf 7449976939) (lf 7674521149379438624776) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379382255801213173892) (lf 9371648630159615164432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 117658348077086) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217821732469624815622) (lf 137997837058056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826975031351) (lf 738667308461096972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 26939175854093) (lf 9371900831738748370960) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384938639) (lf 1135023662652096552) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 137998776467478) (lf 5436416017) (lf 5436416017)) (node (lf 3359007) (lf 882787997316579350) (lf 3359007) (lf 3359007))) (node (node (lf 7822230220957885309060) (lf 7896071238244798824472) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103366241058964) (lf 123156980039726) (lf 103366241058964) (lf 103366241058964)) (node (lf 16980353237) (lf 1130534360165761072) (lf 16980353237) (lf 16980353237)) (node (lf 3195235) (lf 8707610890496253411364) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9463472261) (lf 1008913530458210348) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 774706000279437342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228243487) (lf 7896161338824648720460) (lf 4228243487) (lf 4228243487)) (node (lf 139104127639725) (lf 8707601867903835865096) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42333143965709) (lf 1008885487810969616) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 918828887084204072) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1071941932861472780) (lf 57729796874249) (lf 57729796874249)) (node (lf 1720444884563640382) (lf 129751902421006) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 97316511015049) (lf 7084261376612771282968) (lf 97316511015049) (lf 97316511015049)) (node (lf 35737416605737) (lf 8264952087519248678956) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1269864) (lf 14430134419) (lf 14430134419)) (node (lf 3391789) (lf 11140530214) (lf 3391789) (lf 3391789))) (node (node (lf 100615582834823) (lf 139648178307096) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617260679318) (lf 7822320306140008218676) (lf 100617260679318) (lf 100617260679318)) (node (lf 843877) (lf 1130512371275055172) (lf 843877) (lf 843877)) (node (lf 3309941) (lf 792724801801551910) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 9371720695450234617886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702576) (lf 139654889193596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 140203773485231) (lf 1062924286098341896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 95667175669776) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812916909) (lf 918833285130780712) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 1130517865209397262) (lf 1679437) (lf 1679437)) (node (lf 3293443) (lf 107762072190996) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 1143997876691861528) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 8265060173910305767468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134423) (lf 1130512369127571492) (lf 14430134423) (lf 14430134423)) (node (lf 3350935) (lf 13288128568) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 864776894657396764) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 8265006136212335362102) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 1071965573368102982) (lf 1990819) (lf 1990819)) (node (lf 3506557) (lf 7305793455477668479024) (lf 3506557) (lf 3506557)))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 8264961087021922041886) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 1130494775062216712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047094321) (lf 74774710386696) (lf 7047094321) (lf 7047094321))) (node (node (lf 9961448974183116652550) (lf 9298023783451228373008) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 918844280247222312) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 137998642249748) (lf 130306960629957) (lf 130306960629957)) (node (lf 3408145) (lf 96767089967126) (lf 3408145) (lf 3408145))) (node (node (lf 117108525670547) (lf 9371729699350954491928) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987412501) (lf 9297969756748374245422) (lf 64324987412501) (lf 64324987412501)) (node (lf 1646745) (lf 1130533259983028262) (lf 1646745) (lf 1646745)) (node (lf 3293511) (lf 13288505414) (lf 3293511) (lf 3293511))) (node (node (lf 1269907) (lf 8264925057125391384604) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 9371909859828724056118) (lf 1400987) (lf 1400987)) (node (lf 129757741613220) (lf 10402840680) (lf 129757741613220) (lf 129757741613220)) (node (lf 10201096216) (lf 129749620686904) (lf 10201096216) (lf 10201096216)))))) (node (node (node (node (node (lf 548875) (lf 783715955829489692) (lf 891820486278299716) (lf 548875)) (node (lf 156134677913612) (lf 7527091322972686172188) (lf 156134677913612) (lf 156134677913612)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 7047274535) (lf 138004682145902) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760533807327459983364) (lf 5829855753602429288464) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061861) (lf 8265006123018195828766) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907571875973) (lf 1130511267736879112) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986913395) (lf 666609717644263436) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938927759) (lf 9371846788543219826704) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 1144024264971190312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 10403102742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3326229) (lf 10067181590) (lf 3326229) (lf 3326229))) (node (node (lf 99516071190661) (lf 7896017195049270280216) (lf 99516071190661) (lf 99516071190661)) (node (lf 93089501971846011145191444) (lf 7379562416274619760686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810587) (lf 138000520904752) (lf 1810587) (lf 1810587)) (node (lf 3178833) (lf 13959594064) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 109964249595944) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 116558702215196) (lf 352291) (lf 352291)) (node (lf 16980091061) (lf 117661166649416) (lf 16980091061) (lf 16980091061)) (node (lf 16040943787) (lf 9127264264) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 8264852992934283558928) (lf 1006739467) (lf 1006739467)) (node (lf 7181033515) (lf 9371900839435329765406) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 10403020812) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13798732086115580952630) (lf 747674507715854348) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 26939175837705) (lf 6420169582758764707864) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 1144037459110920232) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 16845684774) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326245) (lf 96768029491236) (lf 3326245) (lf 3326245))) (node (node (lf 47832447000599) (lf 7822320290746845429784) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 8265105211006091182126) (lf 30239992635415) (lf 30239992635415)) (node (lf 9298167940976408625308) (lf 108862053597240) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3211625) (lf 891802890870915108) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11074117765) (lf 963869282075697204) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 963857187447570462) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 9371954907919625748556) (lf 17114341567) (lf 17114341567)) (node (lf 139104127393965) (lf 8707610875103090622472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743115) (lf 7379472327789397770256) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421184014633310388236) (lf 1135001672419213352) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614601) (lf 698139315632504846) (lf 114912455614601) (lf 114912455614601)) (node (lf 2089185) (lf 7231862345302922264590) (lf 2089185) (lf 2089185))) (node (node (lf 114910844559501) (lf 9371657641756916432920) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702993) (lf 7896026213243641315372) (lf 3288702993) (lf 3288702993)) (node (lf 186922681532436) (lf 16846274670) (lf 186922681532436) (lf 186922681532436)) (node (lf 3359023) (lf 11141038118) (lf 3359023) (lf 3359023))) (node (node (lf 100615985488007) (lf 9298167903037351002136) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 116560312827956) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 1130533261996294212) (lf 1925349) (lf 1925349)) (node (lf 3277175) (lf 1062940778773151782) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9597689991) (lf 963882476215304259) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 8264925058224903012382) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115624304816) (lf 9298167937122211463254) (lf 106115624304816) (lf 106115624304816)) (node (lf 139654017663150) (lf 8781532959386884407304) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7526974222789667537028) (lf 9371756716550672252944) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 864791188308672552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1495254455284244548) (lf 10403086356) (lf 1495254455284244548) (lf 1495254455284244548)) (node (lf 3514795) (lf 9933078548) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 7822194189957278826520) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 139649520484396) (lf 3691405331) (lf 3691405331)) (node (lf 1761493) (lf 792724804284579878) (lf 1761493) (lf 1761493)) (node (lf 3506497) (lf 950328) (lf 3506497) (lf 3506497))) (node (node (lf 1261021641035644936) (lf 1008892084880736284) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548467) (lf 8265060179407863906358) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 114359612014672) (lf 7047258181) (lf 7047258181)) (node (lf 89619861667856) (lf 8781587024572645507120) (lf 89619861667856) (lf 89619861667856))))) (node (node (node (node (lf 1138821) (lf 10469531676) (lf 1071964470836527172) (lf 1138821)) (node (lf 990895282651873428) (lf 105563585773596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 123158187999296) (lf 4094074925) (lf 4094074925)) (node (lf 7986798631) (lf 76974940848136) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869320014209028) (lf 83572547584016) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999397) (lf 9371846796239801221150) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 1130517864806744072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727329300565) (lf 107761535320076) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 711647915559436422) (lf 9371864802941729341456) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015240155303) (lf 1135019264605519912) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 882790749182656534) (lf 1712209) (lf 1712209)) (node (lf 3424537) (lf 7305649325995941199894) (lf 3424537) (lf 3424537))) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 9371810776238875213870) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 1130512369932877872) (lf 2056395) (lf 2056395)) (node (lf 3375457) (lf 966760) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 1597480) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 139648446742556) (lf 1400995) (lf 1400995)) (node (lf 9298023808193998979228) (lf 9371900862525073948744) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389501029) (lf 9127657480) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624254603) (lf 783705503087001616) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 9298167906335885885470) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1130500272888872972) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056427) (lf 6493929531958414721038) (lf 2056427) (lf 2056427))) (node (node (lf 10035244958226898321416) (lf 8264843990133075312664) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288719405) (lf 7084333445201925619756) (lf 3288719405) (lf 3288719405)) (node (lf 123159329734800) (lf 2056248) (lf 123159329734800) (lf 123159329734800)) (node (lf 3309863) (lf 114360215797796) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546404981246148614) (lf 8265060162915189489688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 100067638165556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1040471) (lf 10402725944) (lf 1040471) (lf 1040471)) (node (lf 3375473) (lf 882795693897973796) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 1008906383028650038) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 6641602572536254922782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819226783) (lf 138552693194836) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930401964) (lf 7674638242969750470664) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112711552835723) (lf 8264916043329066860560) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577771) (lf 900815587817930792) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 738675560569667598) (lf 13490495625) (lf 13490495625)) (node (lf 16980385985) (lf 792711606722494478) (lf 16980385985) (lf 16980385985))) (node (node (lf 7674638247921714299016) (lf 819738698689347608) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477585) (lf 105564659515436) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 747687708499165220) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359031) (lf 114361021104176) (lf 3359031) (lf 3359031))) (node (node (lf 6715326495144419672198) (lf 6641539521041959993372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 138001863573572) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 891809487940681776) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 14228676692) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 98966650126366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 698134917183275016) (lf 1630403) (lf 1630403)) (node (lf 7449976881) (lf 8781541966586139164680) (lf 7449976881) (lf 7449976881))) (node (node (lf 7527046286980976582788) (lf 100065222246416) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 1008906378532012072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 137998641856532) (lf 130305886871749) (lf 130305886871749)) (node (lf 3293449) (lf 792714902036152340) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 6641611576436974796824) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 9371909854331165917228) (lf 16308936883) (lf 16308936883)) (node (lf 1761433) (lf 1130511269750145062) (lf 1761433) (lf 1761433)) (node (lf 3227973) (lf 13154189380) (lf 3227973) (lf 3227973))) (node (node (lf 84122774184073) (lf 7527046286976412385308) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 123157516910646) (lf 1564851) (lf 1564851)) (node (lf 7315693605) (lf 1130534362313244752) (lf 7315693605) (lf 7315693605)) (node (lf 819734301515366416) (lf 1071953475720249392) (lf 819734301515366416) (lf 819734301515366416))))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 936857582063714374) (lf 1204359)) (node (lf 1288063580368977934) (lf 7822320292945868685340) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107757) (lf 8265096213702441074752) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 666607519426314248) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499205) (lf 702640709391581200) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 8265060166213724373022) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 1071941932593037320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13724936101522781667380) (lf 130851279847436) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 783713206178758790) (lf 138548129792016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 96218744414351) (lf 16912449576) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 936833944711200790) (lf 5436448785) (lf 5436448785)) (node (lf 3473693) (lf 1062931982679736342) (lf 3473693) (lf 3473693))) (node (node (lf 7822230220957885309074) (lf 7527136356769936703512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103366241173652) (lf 8265060175009817395246) (lf 103366241173652) (lf 103366241173652)) (node (lf 16980386013) (lf 138000521297968) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 966772) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 783720904101576748) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 9371909845535072895004) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523358271) (lf 123158993305676) (lf 8523358271) (lf 8523358271)) (node (lf 68726792429613) (lf 6125057697579801018376) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155085) (lf 918813493921382416) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 810742494416699432) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 936833944040112140) (lf 57729796874309) (lf 57729796874309)) (node (lf 208915598770236) (lf 9529917454) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 79724190736521) (lf 6346391613663047041048) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622097) (lf 7527082324569524437036) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 16845946950) (lf 16309199059) (lf 16309199059)) (node (lf 3244331) (lf 11006804004) (lf 3244331) (lf 3244331))) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (node (lf 855784546461073558) (lf 105565196386356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 23623114832) (lf 16845275192) (lf 23623114832) (lf 23623114832)) (node (lf 3178869) (lf 792724797640802342) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 1543577607) (lf 1543577607)) (node (lf 30239724199943) (lf 7895981169550786134046) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 139652339056726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449960495) (lf 891787497708126216) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293082253) (lf 6715398548333900709904) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 819754091852234792) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 891797947900542990) (lf 13758980235) (lf 13758980235)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 954846689523728408) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 112161729380396) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 137999715598372) (lf 1761367) (lf 1761367)) (node (lf 3359035) (lf 11812110384) (lf 3359035) (lf 3359035))) (node (node (lf 7896026205551489900678) (lf 9371657643955939688476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11511056563710617616424) (lf 9298167918430513791028) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1990891) (lf 108862053875782) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 1071953475719856176) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 9371756724247253647390) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 10402988040) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726417) (lf 936823497203253256) (lf 7315726417) (lf 7315726417))) (node (node (lf 25840603750407) (lf 105562780467216) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060943) (lf 12885426216) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 936833944576983060) (lf 130306155323589) (lf 130306155323589)) (node (lf 3244301) (lf 81371645935636) (lf 3244301) (lf 3244301))) (node (node (lf 86321931657363) (lf 7822203197156533583896) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 6715425586424339398702) (lf 1482805) (lf 1482805)) (node (lf 1745049) (lf 1130517866820010022) (lf 1745049) (lf 1745049)) (node (lf 3162439) (lf 114362497499206) (lf 3162439) (lf 3162439))) (node (node (lf 84122707067016) (lf 9371720694350722990108) (lf 84122707067016) (lf 84122707067016)) (node (lf 1466539) (lf 8265096208204882935862) (lf 1466539) (lf 1466539)) (node (lf 15906676933) (lf 130852286480488) (lf 15906676933) (lf 15906676933)) (node (lf 878287699444989976) (lf 936857579513495608) (lf 878287699444989976) (lf 878287699444989976))))) (node (node (node (node (lf 1597579) (lf 107213926793256) (lf 1071971067906293840) (lf 1597579)) (node (lf 104464276209814) (lf 7896125283639350624284) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559197) (lf 9371954901322555981888) (lf 12953559197) (lf 12953559197)) (node (lf 16040960235) (lf 675614717875765256) (lf 16040960235) (lf 16040960235))) (node (node (lf 900799099506311300) (lf 6346391609265000529936) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347826477860678565896) (lf 123155906297886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575462789314) (lf 698136016963354636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 65427854778423) (lf 7231862344203410636812) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 44531361898509) (lf 9298167898639304491024) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010555477762724118670) (lf 1008923970718318632) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223377) (lf 1130534358420930582) (lf 6510223377) (lf 6510223377)) (node (lf 3178789) (lf 7674737329858134196246) (lf 3178789) (lf 3178789))) (node (node (lf 1237015) (lf 8265006119719660945432) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 138000521396272) (lf 14832803997) (lf 14832803997)) (node (lf 3228003) (lf 792723698129174564) (lf 3228003) (lf 3228003)))) (node (node (node (lf 10000343173) (lf 918829992434565166) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 810734797835272222) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 8265096220299510841420) (lf 8523341871) (lf 8523341871)) (node (lf 130307900154029) (lf 6494001586253917896712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217707533) (lf 1134986279256391696) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 11543085096) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455614661) (lf 1130534357749841932) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718399) (lf 130851414065166) (lf 17114718399) (lf 17114718399))) (node (node (lf 114908697059465) (lf 7526983234382605828120) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941055115281) (lf 9297969755648862617644) (lf 26941055115281) (lf 26941055115281)) (node (lf 8929188018558074372242) (lf 2056296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3440941) (lf 107763280150566) (lf 3440941) (lf 3440941))) (node (node (lf 118209782161559) (lf 8265096191712208519192) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465886920854) (lf 8265042163909842763828) (lf 104465886920854) (lf 104465886920854)) (node (lf 942181) (lf 936856485035114564) (lf 942181) (lf 942181)) (node (lf 3342709) (lf 882796790993584166) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4764852231) (lf 1135017070347386952) (lf 4764852231) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 6715398556030482104350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047669808) (lf 8265105231896812109908) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140203773452463) (lf 74774709993480) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 9371729694952907980816) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 954862082686615592) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 85221681463310) (lf 59928820162629) (lf 59928820162629)) (node (lf 3318163) (lf 108861583835156) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 6420241640352802766872) (lf 14161191059) (lf 14161191059)) (node (lf 105564995960976) (lf 116559775957036) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430036119) (lf 90170356203556) (lf 14430036119) (lf 14430036119)) (node (lf 3375425) (lf 13959299128) (lf 3375425) (lf 3375425))) (node (node (lf 31337759301653) (lf 900805692213231644) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 109963377180726) (lf 516139) (lf 516139)) (node (lf 8929278100447367282850) (lf 1130534361642156102) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539325) (lf 882802290967740464) (lf 3539325) (lf 3539325)))) (node (node (node (lf 40133852274697) (lf 963886874261880899) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 9297978755151535980574) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 1130500272620437512) (lf 117111747322053) (lf 117111747322053)) (node (lf 1657385143260479536) (lf 8781713103371979554824) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 87420906365067) (lf 9371810759746200797200) (lf 87420906365067) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 13422362664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 1130533258775068692) (lf 121509793800333) (lf 121509793800333)) (node (lf 3457297) (lf 10066788374) (lf 3457297) (lf 3457297))) (node (node (lf 117110136283283) (lf 6715425574329711493144) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008923978503880856) (lf 1071947981182058534) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3342663) (lf 13288521798) (lf 3342663) (lf 3342663))) (node (node (lf 1269899) (lf 9297942725255005323292) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 9298167919530025418806) (lf 2056363) (lf 2056363)) (node (lf 1892455) (lf 16845291624) (lf 1892455) (lf 1892455)) (node (lf 1008913529116033048) (lf 7785480248) (lf 1008913529116033048) (lf 1008913529116033048)))))) (node (node (node (node (node (lf 548883) (lf 878301993364799516) (lf 936856481612562500) (lf 548883)) (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 8265060184905422045248) (lf 4362575917) (lf 4362575917)) (node (lf 7449927751) (lf 138004682162286) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605864921497911300) (lf 684626310882066448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 9371810767442782191646) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 891797947497889800) (lf 125908377247941) (lf 125908377247941)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911371) (lf 112159850332176) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524510375) (lf 13690830888) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 16845553686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3162391) (lf 130851950936086) (lf 3162391) (lf 3162391))) (node (node (lf 117110136316053) (lf 8264952076524132401176) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337364) (lf 7527136368864564609070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728715) (lf 882802294390292528) (lf 1728715) (lf 1728715)) (node (lf 3391829) (lf 13959610448) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 112161125400616) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 117658213859356) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 9224444023324234301610) (lf 107761266884616) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 9297870661063897497616) (lf 2885787659) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 8265105202209998159902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 738675560435449868) (lf 1646665) (lf 1646665)) (node (lf 2072827) (lf 8707800028486463782924) (lf 2072827) (lf 2072827))) (node (node (lf 44531361882121) (lf 7084252369413516525592) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365801) (lf 1144052852273938472) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159329734856) (lf 11812429872) (lf 123159329734856) (lf 123159329734856)) (node (lf 3162407) (lf 11006312484) (lf 3162407) (lf 3162407))) (node (node (lf 47830836371475) (lf 8265042148516679974936) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633258023) (lf 9298167915131978907694) (lf 65424633258023) (lf 65424633258023)) (node (lf 794711) (lf 138001997414456) (lf 794711) (lf 794711)) (node (lf 3260777) (lf 90166933258276) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13221601413) (lf 1008913530995081268) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 1008893184392364062) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819292335) (lf 9372081008709192351820) (lf 12819292335) (lf 12819292335)) (node (lf 1135037413930598604) (lf 792708304966385672) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112709673787531) (lf 7527046280379342618640) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 810743593928343592) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 698140415144149006) (lf 13490512009) (lf 13490512009)) (node (lf 2089153) (lf 7305649321597894688782) (lf 2089153) (lf 2089153))) (node (node (lf 114910844559497) (lf 774702701744554008) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416572945) (lf 8264961094718503436332) (lf 35737416572945) (lf 35737416572945)) (node (lf 186924762046484) (lf 2056308) (lf 186924762046484) (lf 186924762046484)) (node (lf 3408175) (lf 11811618864) (lf 3408175) (lf 3408175))) (node (node (lf 118208171532423) (lf 9371954879332323426328) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 117659824472116) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990885) (lf 1071964473856475204) (lf 1990885) (lf 1990885)) (node (lf 3309943) (lf 91267250585638) (lf 3309943) (lf 3309943)))) (node (node (node (lf 10134560903) (lf 1008918477656555596) (lf 10134560903) (lf 10134560903)) (node (lf 819750800901554310) (lf 9297942726354516951070) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 565315) (lf 9371954913417183887446) (lf 565315) (lf 565315)) (node (lf 139654017630382) (lf 882780301674709000) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7527046280383705464964) (lf 7084369458605781860368) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 900819985864507432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495254455284244492) (lf 16845537300) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 3547567) (lf 738671706507608084) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465171) (lf 8264916047727113371672) (lf 29139004465171) (lf 29139004465171)) (node (lf 7717969971) (lf 7896161321232462676012) (lf 7717969971) (lf 7717969971)) (node (lf 1843415) (lf 1130500274633703462) (lf 1843415) (lf 1843415)) (node (lf 3522881) (lf 966712) (lf 3522881) (lf 3522881))) (node (node (lf 1261038683667218452) (lf 1134992876326158364) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 9298077847537477845046) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 138002668781648) (lf 7047258149) (lf 7047258149)) (node (lf 107212047712272) (lf 936845487301591088) (lf 107212047712272) (lf 107212047712272))))) (node (node (node (node (lf 1204357) (lf 1135014318951071772) (lf 107760059220036) (lf 1204357)) (node (lf 990895282651873420) (lf 8265006121918684200988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 138551351017536) (lf 4094074909) (lf 4094074909)) (node (lf 6912794663) (lf 78074452492296) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432583) (lf 8264825971336519286800) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112224777) (lf 112160789856286) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 85221278810120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727329300533) (lf 114358605185036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 783705509597364358) (lf 116557896908816) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524477583) (lf 14227767336) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 1130511268676403222) (lf 5436448841) (lf 5436448841)) (node (lf 3375389) (lf 6494001593950499291158) (lf 3375389) (lf 3375389))) (node (node (lf 117110136283269) (lf 8264961083723387158552) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 109962840309806) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 936845489918836784) (lf 1663131) (lf 1663131)) (node (lf 3408225) (lf 130857722298476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 116561319460904) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 8265096193911231774748) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 9372081006510169096264) (lf 4362592311) (lf 4362592311)) (node (lf 8389501005) (lf 129751499767816) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 819734300642836496) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 9371954882630858309662) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 882790748511567884) (lf 57729796874311) (lf 57729796874311)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701))) (node (node (lf 10035389090457605750796) (lf 9297861658262689251352) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737416622121) (lf 95669054717996) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329702032) (lf 13154607172) (lf 123159329702032) (lf 123159329702032)) (node (lf 3326247) (lf 11006705700) (lf 3326247) (lf 3326247))) (node (node (lf 87421443301523) (lf 9298077831044803428376) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 8264961099116549947444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712735) (lf 16845176888) (lf 712735) (lf 712735)) (node (lf 3408241) (lf 891802893152731172) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7231862348606289805445) (lf 1008913531129298998) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7527046288075924013086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 139652204838996) (lf 17114325167) (lf 17114325167)) (node (lf 9298226494919463764140) (lf 792708308187611144) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86321394720901) (lf 9297933711458680799248) (lf 86321394720901) (lf 86321394720901)) (node (lf 95119232770189) (lf 11677319208) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 747682759824424974) (lf 14027399305) (lf 14027399305)) (node (lf 1843393) (lf 8781442890692871716878) (lf 1843393) (lf 1843393))) (node (node (lf 936845489248256140) (lf 864774695634141208) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783085) (lf 8265006130714777223212) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804037) (lf 792723704772952100) (lf 14832804037) (lf 14832804037)) (node (lf 3178809) (lf 11812012080) (lf 3178809) (lf 3178809))) (node (node (lf 7895918115861830975622) (lf 86871887822876) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 8265096207105371308084) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 138001863589956) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 936845484885475376) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 7896017198347805163550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1130480481410842632) (lf 1663171) (lf 1663171)) (node (lf 7449944145) (lf 936823496263729160) (lf 7449944145) (lf 7449944145))) (node (node (lf 1171471) (lf 8264961079325340647440) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 1135007169977434152) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 882790749048438804) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326217) (lf 81370840236052) (lf 3326217) (lf 3326217))) (node (node (lf 29139004465157) (lf 6715398552731947221016) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 9298167914032467279916) (lf 12282388627) (lf 12282388627)) (node (lf 15101239497) (lf 891803996086911014) (lf 15101239497) (lf 15101239497)) (node (lf 3260741) (lf 129755526299716) (lf 3260741) (lf 3260741))) (node (node (lf 10268893333) (lf 94568469331996) (lf 10268893333) (lf 10268893333)) (node (lf 1564843) (lf 138550679928886) (lf 1564843) (lf 1564843)) (node (lf 7852564549) (lf 138002668879952) (lf 7852564549) (lf 7852564549)) (node (lf 13087408144) (lf 8781713125362212110384) (lf 13087408144) (lf 13087408144))))) (node (node (node (node (lf 1335431) (lf 963857187447791646) (lf 1071965570348154950) (lf 1335431)) (node (lf 105014031999119) (lf 8265042150715703230492) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107741) (lf 8265105220901695832128) (lf 8389107741) (lf 8389107741)) (node (lf 7047028777) (lf 675614714654539784) (lf 7047028777) (lf 7047028777))) (node (node (lf 110511187435657) (lf 7526974222785304559632) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999369) (lf 9298077834343338311710) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 1130534357481406472) (lf 1630279) (lf 1630279)) (node (lf 13724904574675183108148) (lf 9396207628) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1187857) (lf 139647641436176) (lf 1187857) (lf 1187857)) (node (lf 131403384971431) (lf 17046683688) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223433) (lf 1130517865746268182) (lf 6510223433) (lf 6510223433)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077))) (node (node (lf 7822230218758660702340) (lf 105563317338136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517749035156) (lf 116559910174766) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101304989) (lf 1130533260654116912) (lf 15101304989) (lf 15101304989)) (node (lf 3539297) (lf 747687701855387684) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630683653) (lf 11543273516) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 9298167905236374257692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309039) (lf 138552156323916) (lf 4228309039) (lf 4228309039)) (node (lf 68726792233005) (lf 738665109437841416) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944059559947) (lf 9664004112) (lf 15944059559947) (lf 15944059559947)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 85221547245580) (lf 44535120437257) (lf 44535120437257)) (node (lf 1139548160517701820) (lf 114358739402766) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 97316511015053) (lf 6420178589958019465240) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362477615) (lf 98967589650476) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 13959913552) (lf 14295916691) (lf 14295916691)) (node (lf 3309867) (lf 11006820388) (lf 3309867) (lf 3309867))) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 104465887019174) (lf 8265006135112823734324) (lf 104465887019174) (lf 104465887019174)) (node (lf 1843421) (lf 16845291576) (lf 1843421) (lf 1843421)) (node (lf 3195253) (lf 7674638259462424887334) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2617319431) (lf 1008913531800387648) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 8264916051025648255006) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806208975238779568176) (lf 138553498501216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927727) (lf 936823494652919816) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479126669) (lf 7084333429808762830864) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 864790088797028392) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 1130512367651176462) (lf 15772246155) (lf 15772246155)) (node (lf 3195139) (lf 96766955749396) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 1008889885857480728) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 7822338316140471222316) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391803) (lf 11812126768) (lf 3391803) (lf 3391803))) (node (node (lf 7896026205551422750854) (lf 783712100156768284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11511025036863824265240) (lf 9371954894725486215220) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1925315) (lf 138001997692998) (lf 1925315) (lf 1925315)) (node (lf 3441021) (lf 96764808331312) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 16845438984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726385) (lf 1062924286098735112) (lf 7315726385) (lf 7315726385))) (node (node (lf 81604190059559036492267526) (lf 7822284257551779889168) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 25841409253391) (lf 1008911876090232872) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 1130517865612050452) (lf 114912724033677) (lf 114912724033677)) (node (lf 3162383) (lf 90170020102166) (lf 3162383) (lf 3162383))) (node (node (lf 99516071190675) (lf 8264925054926368129048) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638579237) (lf 98967723868206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843401) (lf 91269867831334) (lf 1843401) (lf 1843401)) (node (lf 3211591) (lf 13288407110) (lf 3211591) (lf 3211591))) (node (node (lf 1286299) (lf 6715398554930970476572) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 9298113876334496874550) (lf 1466523) (lf 1466523)) (node (lf 15906676901) (lf 138004682096744) (lf 15906676901) (lf 15906676901)) (node (lf 107212584583192) (lf 108858631045176) (lf 107212584583192) (lf 107212584583192))))) (node (node (node (node (lf 1335443) (lf 95668450738216) (lf 114357128986704) (lf 1335443)) (node (lf 104464276209806) (lf 8265060165114212745244) (lf 104464276209806) (lf 104464276209806)) (node (lf 16980123837) (lf 9372081002112122585152) (lf 16980123837) (lf 16980123837)) (node (lf 15906726091) (lf 90169080578056) (lf 15906726091) (lf 15906726091))) (node (node (lf 900803497552822404) (lf 6641539514444890226704) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 138549069316126) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 698139315498287116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13798732086116386390102) (lf 7305649320498383061004) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 26939175854089) (lf 9371954874934276915216) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715651750) (lf 1135024762163740712) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632368042000) (lf 11007123492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195173) (lf 891795196571336726) (lf 3195173) (lf 3195173))) (node (node (lf 17044108140563) (lf 9298023787849274884120) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353229) (lf 96767426084912) (lf 16980353229) (lf 16980353229)) (node (lf 3309923) (lf 8707655926492527198244) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074084997) (lf 11677491246) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 900806791724859422) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 9371900864724097204300) (lf 12953575607) (lf 12953575607)) (node (lf 139104127590605) (lf 747672308692598792) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 1143993478645350416) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 954857684640038952) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 85221547343884) (lf 13490512069) (lf 13490512069)) (node (lf 140204511707326) (lf 9530425358) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 114910844559503) (lf 86871619387416) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288703017) (lf 9371756731943835041836) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 15838961772) (lf 1744981) (lf 1744981)) (node (lf 3457325) (lf 114360350015526) (lf 3457325) (lf 3457325))) (node (node (lf 100615985488019) (lf 9298113859841822457880) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 9371846808334429126708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942183) (lf 1130517868833275972) (lf 942183) (lf 942183)) (node (lf 3162487) (lf 91266444886054) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2617434119) (lf 13690830915) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120682653817520134) (lf 7527055295275178770462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187618913452080) (lf 9298122900026426048596) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 139654017663206) (lf 7305793433487435923464) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552835717) (lf 7084360451406527102992) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884133) (lf 1008905279020367912) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1071941932995690510) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326211) (lf 114359142055956) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 7084324427007554584600) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 117659287601196) (lf 105564995944592) (lf 105564995944592)) (node (lf 118211594469526) (lf 1071946881670430756) (lf 118211594469526) (lf 118211594469526)) (node (lf 3408193) (lf 852024) (lf 3408193) (lf 3408193))) (node (node (lf 31337759301641) (lf 918820090991149084) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 7896107283534492270646) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 138001997791302) (lf 1876069) (lf 1876069)) (node (lf 3359103) (lf 891809490222497840) (lf 3359103) (lf 3359103)))) (node (node (node (lf 40134926016521) (lf 1008922877850550356) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 9371765731446508404766) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 85221278416904) (lf 125907840344261) (lf 125907840344261)) (node (lf 1657385143260282928) (lf 78074720927756) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 96216999387275) (lf 7527172381168909221904) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 954873077803057192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1071941933398343700) (lf 130305886822541) (lf 130305886822541)) (node (lf 3490065) (lf 107762206408726) (lf 3490065) (lf 3490065))) (node (node (lf 86321931657349) (lf 7084360455804573614104) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 7896026214343152943150) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 1130534359494672422) (lf 1810643) (lf 1810643)) (node (lf 3457357) (lf 13959495760) (lf 3457357) (lf 3457357))) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 9371954895824997842998) (lf 2056347) (lf 2056347)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167)) (node (lf 1135014318682636312) (lf 7674737355146901635140) (lf 1135014318682636312) (lf 1135014318682636312)))))))
set_option maxRecDepth 524288 in
private def p29751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x198a8aec3f506391c1e3e68706a2b70e7c12f515388d6011c8a947718ef61dc4351408d844602328acc5d10ba6008a8abc2ef021d455623483a92262452489ed13d0ef5454e27f849089fb13f42778590a2a3181c24c514f86120b3405782b2a29b1d6c3e4479b8f9e1e6c2e047718f161f1a36ec6dd0ee11efe3e687bea1ff088c02b808d8c1a43fa045c61d0c95000604580010119452e233802d08f143a630e86628ed70ac420046a5a1d21daa350c6a50b7e1a828a4c2230c1e097a136c22b04d9451e178825ca28b114410e51438f521862384c39f07021d3c38451418aa2064a89fd07b0eed44f63c5872c8ddf1bbc3ad877d093144ee2ad8590a273186489bd0cf0f4544d6179825ca1b311b426090d8a11301dc844513387521c22750c02b004e3a82898c60b0aae126a897d11d00b21ea404486ed8f161bb21dec1f100ce027a1ddc3bb07da0ef2896c03b026a441a85fc221217d1c261118708a2570bbc08946f98f861be2894c00f001607322edc00b039d09ae2ed85cf061e01bc13547098c0a017c12f449d88da1272250c22302ae07741cf825f035a1cac3d58708873701c4250439787360f941cb41d58076026400980e683a3075400a81d0a24f449c8948f2f05163d7a894c28f052e3c9a893ce2d1c4a0a3470f512584520114123498b87a20f0c1e6898aa24705640c846518036032c820464d8ca217143265121817a42ec31b82c7223f1f6439fc7b30e7d1d0e3b48742a23b180c30c511b85420c0a88cc5f9049d087e1f483e3043d09be224844d04dd445e22383b4a22b05640e751138b86171433051118a3a145461a510f8d52044a886c0bd143d442e30c87758f461f343ba84988473088401882bf047144260ac8196a20f02a40734fe19fc63f943348fe0a1af0f8486b87d0a0ab07e482a85908eb30f843b48758841f07dc107510581520392881c1fd03ee039229ac5350d111ede3e787b6a20308b41558022a1cb016487250ff8742097a87ec44108c943ee307849988d2126287cc46900c6126a87bc369080143d61f483fb05c543ce0258192a1e308ac30985dca1df199437450ed82c2156c29e50eb810e1c7e38f90e98f9e1baa873c6650f451e168678784a1cb11a424c808721c71dd43e686e8a1c312ec2578c88a1bf147445b4db59b6a0df468145438a8643763eb87898f961e2286dc46b099a43660208492a1af1f843aa50d58862115a869c40908b111de2338476a1a31c74867c7cd0ee9433686690cf1e8209c479750cf851209f479150cd9e4a3d3c13b8f38a19716142c7850295cf0e8457350c9844208e2863c0670135431620886b0a187119c2f284b508ed1c8637a8720a183198c1548400a17f0df42f3803504751d3e1eb87278e4e1f343a750bd82b2064a076c21d08a2113408940e981d20034076476788921d9a850c431214142ee20a86370d6942e63c987950ec908760fc821c83371a9c2cd86b6832b18bc81c40a3832a003c0cd40a18146002c05046d98096123a36bc0090db21b5a311c62309b142de05684eb01cd42d61a790648e1b1f2c38650b3889e1afa858c5e7047142be115826aa12f11b484b50ad8456185413550ab815e0c5408550a986e21002853c5990a0d42961b483b6a147012c0cb50a18816116a3a8d0990ea11afe35486be8ea71eac3a942678456099a24fc46d093d427e2358229009a008a36ec6dd0f75337e6708cdf0b2142762fc804d0921426e3c58770a1331f3c38f449f8aba130c24f50978aba130c251472582b61002370c6e10e491c163708704816707f4059430d861a0c1c200509588da127a849c46d09414246308908f8c2a0c7a844c46d211142362fb864aa1171aa413786130d7d422630a84a0a10f08ac137502d8b2e40b2842c4270419420e0c5817b004508362ce820c894b11b4252508188da1854252507783ee41da83fc22b0c2a09ba83ec6c50d8e1b0460d476f8a66154a37ac7c30de91c0e0b9876f0f561c0a83dc7cf0ed541e6388878e8e771f5439d507383ee41ca83bc5a1083a083a817c5a1205d41ce2d19072a0eb1dac3e787a4821b07e40fe810ca0e710ac10750718c3a1922837c74b0f961f5a836c5cf0baa197a835c5c30b8a197a834c7170fb51ec683386310fb219fc371c6e30f61419e209904ca0cb106c232506381ba083a830c22d045e100282fc2a905d1417635384290c8a1ada82dc2771e6d0ebe21783aea0b3411c22c47338ebe1c463ea87108dff411c22b46e58dca1bfa36ac6d50e660a9a82bc109043d41560b0821c8e931f543a4505388de11c42c847af8f5e1a0a828c34d08b5413e31882c6a09b18c435a504b86d241261548421080123161a1834d1189411e3e9875ea08b108c0c0845ea0870d741745041841e082c2118196875f0d8c1d7476783f206dc10e46678e3a19963e68726822719942e686668223044400981128dcf1b9c3b347998daa1e642e0503f86061eb43a2c7e10e8940f60ac8022a07707e410f50398cfe40de35a87af8f5e1f4e3ea87d28e371f8438d47df8fc21f7a81ac0b505d140ce20c8464a0631084172502f83ee0384816c427041d40ae21884090652116c05c8765040a1c5e3728716a05302e4102812f0e221f5437d420d83ee060c106445f83ee083222ec45f07b21172813c409040540961e4842f08b9) (ReplayFast.packedGroup 6 0x9f41788acc9f5b42643d2911c9f471dcc370823a9e57019c04c4f0d83da0262785c26d215e0934825824a9dd317e4126419f833e0022764c41b08ca0fbc1744ec78bf2092a762c2d704953b0e01f82469d8301a404c4eafa13208ea755c1810846168422f4479807211e411d853f231d142e302828304b9141628285810a153a8e307806305e6422a74dc60f00c619948ab825c9d3317948b88ef69d030c6c309908685db0564176911495130c6c82b47a788920ee23bac6030ee903e607c8eae85a70b4c055c62101551e160ac90a28eaf1d5c3d3477d82c6008a07cc77d00ba3cb407c8a8900d2129c79384cd1e5e3ca489c82930cde1e123d9c5cd0c8d1e1679990631e4902ae05582b28efb46bc79540f981f23cb4792867b1e5d1de626e90c28a3f43ec3c2851e82ab0bbc1ac40f995123cb48d780f91d823b2476391a5099a3b14253857b02a91be6225840082ab179437c8ef71d0205543d186650f66019c755915b1d851be683d87a502ab44741408ec281f346bc5448f2d099a3c8c2538f2b01f23cbc87d877d0e5e3ebc793805b02aa456c78540f9a1f61de437c877d08d2016c111806703e21ecc7d68e9b01f20a047d18e9882ab179414086190f4a1e8c83d8f0d1dee019c0f887b31d3103e603387b31d46029407c8213039e44540aa8ee9005e1b7a786c05b0cca433c8ad90fb1e1946ee02f915aa35f131c54451ab8c2212928bcd0cf21f544e630184990bca44e274fc45120753a762f286189d333a7c74c8e9d21f61794867913d8f4644727d1c05b014a047487d913d0ef20e7437c81d1042603e274dcfa71d3646bc7d1514d82fa058a7d5c5e30c313bde0199178951346ac7d5914d15123bda5eec5ef08f12a264d18c25034a068c5ee91bb151147160d2849aa387154424951c185e209727d7c6050c1e3eba8dfc41d08bd46f62218218a377112410c51b986d6058a8dbc069013946d62d0820aa36744fc24d51b18b0e140a8d7c03322f2180c8c951ad80d2418a8d5d14d03e60e5c5dc8f271da60e0479a51a982ae00bc05286d6a34701ac84a514d9e5a468c035914ca3473cb484a914ca33b13540594d5b9ab2356c2c84fab9f56019c1de800f03a6466e89781ce9f573cb41de804100763eac04989011f5b3abc08e8e869f57019c84a8fad1f5e12d47d5518580b60bc4302825ca2931844251513da1f644f48a4517989be430a7d6c4af09523eb2898c05d2261422e84590faa2ab17d4248514d9e5e12bc79551478186008a898d0fb0c1e0bc4845512f889240ea890c5970846083a858c5970415422e3be872f04b9418e18890578c2642ba827c61509454106259912ea05307dc82047e1882640a23eac60523091f3e20a91208f9b08ac84547cb882a413a3e2c46b23451f0e037919c8f6700ec8cd47ab80a645e23d0c3a122991d3e02b874e8f3f015c8a3479d80c645523cac46922611e4e11090b08f1716848314237844208da11ec221047908ee110823a88f7119c23d43af87820eba130c22304c1126e234849a84bb088c12e425b8446096a3b4c44d20ad1c663b487188e031da438047818f2a1e4a3adc7950f011b7e3ad86de8db71e2c36d477b8f161dea3bfc7b30efd1cc63d987308dfb1ecc37e474b8f961d2a1f0c7d507c11d363f0874c8eaf1eac3e246d38f861b4a379c7cf0de500263e680088b831e842e047378f3e170239ac79d0b810f863ab83e0854f1cdc15346d38e6a0a9a004c6d300111b6e36d80088dbf1b7c004516183ee45828a8c05d22a145260319148873711b41cd426f845609ba88cc229223114d63558534847317b411c50ed88e243b287dc06321f5188e2378622a17f0a3485f46d988d61b6285ac4412169127e03a849ea12f01d484b50ab80de42aa816c1f72059058e0fd81628d131aac34442b3845a0aca134c22b04d1136623784d8841307dc104420b83ee082a108c1f70421093e114824e849b08a4126424984520922125c2290495123e235848e892b11ac24a46278d5a189a251c46d09450dce11783728a7b11c429e42478452091a10dc1f9043508660fc82188d6f1a9c35b51a7882e1aca248c46b09211236235848ca29f08b48a7507f80ee41fa84ec46b213941762cf905ca34b01740318ec0a34713dc24851a187ea0fbc1db519f835e008a8cec13b0139466e0a0809885db03f4011425f8c0a088c873825e85cf0b9c1f382eca3331304849519780d646563089092a32744fc24c51538bea454a825c44720954646020809ea31f0dd40cb472f8eb61cba8adc28122b546360f9803d230d462e26a8506a313010426683bc8e130a04384518780d2027a8c2c281011a439e8738618a3070264006810e97bf0e8c2ab8bde8ca3168432847878faa1e1a8c0c73308a9420603b908088f3119c23c517f8446097a8adc2230c0a456a8a7c621229d45f63018498a2f704640435135844644d28bcc605228d45de0568590a2eb01c425251738bc644728b8d075223945be87780828943017c250514d84fe015c306914c8e9f07841c0874ea2db17bc2a086968e9f09fc1d0874f01191bde3e686f6a2c707cc8b147558fc21d541f05147844609ec8a3516b8baa198a8b4c1f3007a026a8a6c08d0d0a1a8c8a6872ea2cf07b404f5165807a02628b1c03d013d124e2358492a2c31674105515f8b8a)) (q (ReplayFast.packedGroup 6 0x349c25c92d78ce2371a847c3fb07e207f40fc8115211e0e6a950cd2718ea0a5497292df25c2009c09292a125ae4b7497652d7a54231d469392e5052a0fec1f881fd03f2130c96b90930c2a0c7c08a8148a5df014c02a9097198d4bb63388ddaa5434b940fe81fb25be427c95092eb18ea349c9708125004e4acc14a92b925da17f43098d6f00ae472c0438cd50dd219943d552ed8bca18743318de10c02450c013917b010e335402b831b1add4bae95c8db8a54331d469392e525be4b84092802703fa07ec84f829500b2021c37687a9254244742f18dcaa54331d469392e525be4b840928295004e4a82970c1fd03f6427c6938caf25ce4b8465d52e78ce2349a970c02d25c14b7e9728d2718ea19c496f8ca7197600ac970d2b919624b9c97052e9995e4b462fa92d0a5bf349c33892e518ea0a5497492df00b247f468f52e9a572350a973c117021a4b52972cd270cf634da963d2c71a194b8e3388deaa5c30a5496e52df852a163c2c2858b1ab647f4338805700a6376c6b78a8919a94b7630190e4a5b74b1c65052d98256049465a52d7821a130c69388b325ab047c0928c9ca5a70a248f352d189ea022a967c05909354b360fd81f70092064a965c61d21e14b262fa92bca58f07ec0fc855d039d4b162f285e71b0e01346a752c38c021862960c23f05c54afe2fa84c9257b13d4248515983f607f48ac52bb86fa0e8456a52b39a4e4acc69f52b98986465295bc0a50236030295acd33095634ea5abc041007e00f40fb89ed07d216141fb858b0732154c59a817116ad4ace33b8d3aa563129c25d91f91ba94abe0fe81f906360452667cccf05ea0bc46be4ccf8b1e16142c58ccf05e6337a956c1fd03f20452955cd6b05e2334a953c1fb03fa4a9a8e5c1fd03f2045408682ef022e472a954d0ef010d4a9e12582290b92008a952d2a5051209f46a652a59aba09c46bb52a3827a0432950c0590c0617948a18086a3db185403b91eca53f02fc102529da0b21ad294dc22d04560c7294cc59d016202a42c883eb041d4a5e839804324f94a560e081c700454a4e235846f0a014a4619e807b02654a3e22481c9043930662d385a918314a3622481b704314a2e0dc821aa51306e410e52858892071410c412f8b6a04bc380c7010f2d0b2606e8210858b0b241ed82c4a00f104c05c82049cdf401c73784ad202149f62d1927ca0df101c1949284871741bc1c552818b464a02943c18322c149b6211926ca50b0a8416352838b2e4112940c18124f949fe06b9072a4fb10ac22f527b81ae082a93cc2a106561f3a93bc361080149d60378266a4e70cb41508633017e0b1a2a3c5470fad49c60de83b8a4df11041a98464a4db0604104526b8bee092a934c63124ae1ad2933c1650729494e2209252a4cb0a848fa5263816a4962930c7550e720b0a92fc07304cd1cf62068363078608cc1c2873d059149762fb8248a4b7094c17e525982ca082292bc2a10fa21f643a2873f0dc60bfc16182770cf9495606b9076a4a70d4c819525185420cb4163473d8e961cf2927c691070d151e3c48546a22f098c88b524d8db61cda925c4110d221aca923c0d1248d49261e6834908ad491e0628022a48b0da41ca52438bea124a920c6ff0d6548fe22b9215a08e1ad2272d21509c90e1e20883870d6548f63098268a473109c91c523b8a6e058a91cc597242548d606a8209246a0ba291bd23305c548d6171817f246717dc1265231882e48be31486b4a45b06041ca522b81aa41ca914c0d50411489e0378022a44b14540ca5223887e1192910c63120ce487e88f82c2a433113490c521d82d2080a1c3d06f070d486e1cc83f505c906360c6845ea433041481d5217820a0c820f1c70b03c548563ad87da8eff1f643bf84e6a4270354107470b8e221c2a908c2e3055a191a907c04b22a948360248246a417092412385c3001642ba904c597041d481e03a9094a40b07b488a5203807e092a1ebd1d106fe0f5a900c053023e020a8d2c1e1234a1c7c0004207840e164281ec06d207947fe307825ca35f46bc09290ea82b7056c1b94e8180de3a028fec02b024a43ac8f351fb9d020c6c0e48114a3f301c48ca4bdd8a822f72544c06f151147de3d482f98c0a186217bc5e70056181402986eb0dd24264332879304761eac285917f06c6103417b82f923eb1d5439c82c6a2d7173c8b551d98bf247628f9c2870be20e0c041871f047511e62f98478a3e3002c12651ef82a203a28f6c5f9009a3c2a8f5c047091d470e25f91c2a3d3047c87251e78bce46ba8f2c5f9009a12528f1c43f2065188e05686228c4b009c87242b38c4a0aca8f0c02d0111477e0ae853ca3bb17fc30c517b804e014c8bd51db8aba12fc82751d9809a124a2acc5590b21450e3769142a3af12f43e251d58aa21b623e2c0470f89474e01690e4a26b182489a51d186fe47428e6c609004e04648e651d18be208ea303c607004e049c872462789a6189a3a8c36907710f5e3a883d6a39f182412e51cd85f6472e04391c9a1de09728a8c13f021d0216029915121c60212863c1f1218d471e26f8afa9d37019409a80a91d3546be01882b92191469601b837d0475463e02f839f22fd45c62ae91a29f5b00e42558fad04753abe75787a4a2b70da422383b8a2af170c849508b81b214120d9c1b302c5415e0d891009f5f) (ReplayFast.packedGroup 6 0x364c25c8d868c13182489a825d238f0bec6684d7d9aee19c46be516f897a36a28a0ccdd0972334a6d6d17b1949360e0cf8071098201e463c8dad1b26360c875c14d116d360e655819f00e2334403b8d6500a231e469f90eb239a360c6cc50eb894e12e46d48d869b5b067c1f8807107f601dc18e84c100f231e46c18ccf192936a627a909c9b070fc40cf807107f601dc18e8d3f19171874308866298f334fc63c8dad19160a5c14a8d829917322c6c94d53808a4502647c04d1b5131e663c8d3e98ff01bc8b74c7987d20fdc63c85f71b520b640248395049131e68758d5318fe31e46474d539aa643ac8e3520f822a052a8f9c04b0c0d1b7636e916ca3cf184c18890e89b5b43ac63a4d539b5a0a3c6a951c7852e471a63cc28d052e31e28e3cc8f051635728b7c1fd03f20c3c08551418bee0b8412550eb9a5634ec14682931a3e427c69350cb89f2440a856c10d026a04ec0cf509f807e36a616c926a99f312b424c4c878086038a5abc1430076027255cc1fb03fa08ac03b8022916b17cc01c90eb219120c61898110905b0a5c0ef8000905307ec0fe91e6904f4564849482589624ac2411c00b0229207e0378114903b105c35a481b9b2612cc6c5481180ee42b2401c2c310031cfc3b147f782d62e5a303c1fb03ee45022e9c4b10c0d13060cf8d27194a046c0928cc900ca31d20cfd2b3033e13042e987e58bea010426592bc8ba734ec260819f1a4e0fec1f48803045208ac17192a5103620f42e982b9254608ac65483f125363274178881e8ba707dc40085d30452329c05f80b9104e1f9429090930fee208a401c81107d20fec0cf8803007e0b8c69d84c11a4e20746528d2f0572133c55c92b5232a19c46a1481d807e347a408c19f100600fc69d8d270512347a401cd3b1a4e07f40fd8023105a0a4c69547f7895635623f3d2b51a5d13065ab8de5033e130411592d516ae36f465a88291a4e07ec0fe8a8919b2046c40e803f004611b46e884ab0fce0a4c6d447e783f607dc0fc880310221f9c41280970fee22d44178563039e20c40d18d14916b14fc0b592cd19e920765ab8cb51a4e13044148a8919b2046c0cf822b25aa36f42c785850a060fec1f481f70b160b8c6438f2d0512207455d803d116a2ae423a8553157d32be25784b51b712d5e693867b0982163c2c2819f04564b542818d27195e04a41fd81fb07d207f46e084df213e11b4011803f007a0b8c6ae8cf905722d5a84fd2d51b8207ec0fe8dd5095221846108907012a008a657ccb710a319ec69348299a6e349c0cf84c104564b5495981fb03fa32bc2fb803f049a4564011826d23c620a469784df194920a62c785850a0620a41a48850995f349c0cf84c1195e08ac96a83fb07d20b8c2c785850a062d5455e909f09be329c1448cb6a13f37041448d56995f0ad48b78caf190d356e65b82b91ab932be6578cb70cde32ea657c2b90ce6357a643ccb505723cb241ed20f195d1c8e416802289831c8c643872325420fa41fd909f05c6067c69392a5107a130440290ca898313048fc483d9a4e067c69b909f07d20fec171858f0b0a140c6528d2f1a7612d48e348058b1e16142c58cb10572356a391c3e907f6427c1718d37033e349c9568805254a20d415c883d25a61c8c84d90cb1dee4aaa865c041103920f666e82f11aed20d66a682f11999201669392ad07e20fec18e92a107d2427c171819f03ee47cc2e98835100a0ae405f8d59107a466486551f39a6e349c95683f107f60c741f4909f05c6067c96a91f3254a2acc15c8d57096a357296ac1fb03fa11ac0208022a3e734dc69392ad02520fc41fd831d25420fa484f82e3033e163c0fd81f70b0a07f428191f300464a9445a8acca55b0fc41fd831d213e349c6548c9d194e09c41788acea5430fa41fd909f05c634dc0cf8d270b1e161465292ad0a06471c25784a91b81471e952812903ee4a8445a91c71a5d22d604a8895116a02fc45552a1a54a4a82956d2a500824a8668f82b91039321e1fd83f1190d483e15c8d56a13f34dc0fe81fb213e163c2c28503033e349c65281fd03f608a401f8023213e34bc26f88291a4609f469d51f388da34ca8f3c229007e008a40ec1fb03fa206c40e8022a2df00fc953514984f6183c8724ea185c61932701c08721de44d267fc05722de44d264ac1491159067e0cf8d3a99170a446d64c87863e4ab2641c027005a32ba462c8c511e51c8639080c098db00ac0138ca6833f4acc1fd81fb07d207f49508c95033e1fa484f82e325a11fa625391950fd212e425992ea8fd3321c2558c82833f4acc64a861d2542129c69383fb03f60fa41fb858b03fa32fc23585f5213e0b8c0cf8c6d18f2322c15c84af0252321c30891f9029a1fa434485dc833f0fa41fd81fd03f64a8465f909f05c632542538d2703f20a5425d84b325b232d47508f2d1ba2088415c91e723f2452438e8723029a33642ae86ed0fd6227405280531a2a067c9004cbf997e12e425d8dbc997f322c25a8c82992b32fc9508d27192a12ec9714cbfa542129c69392b307f60fa496f82e325c212e42598cff194e32bc658802b09ea483c8478c9f25aa327465f805323e607640ed92da99ff0a541f483f70ce2357c6e382b909ea483c67f8e0307320e0c55a52e1992a349a96fd2a11a4e4b7c64ac67119294b7e0fe81fb213e))) (q (q (ReplayFast.packedGroup 6 0x20d42c546259b1e1b5c6b9410d8932214404580011a7e043407dc0fb1ae6015c31240fb87f60fc464580fb0639189630286248daf336408f92a90f55189663c8d3f07f60fc464591cb0639043624c88510116000463c83fb07e20c7c0868d651b1e3664261908f238e2b32086c4c1199e0434029858b0c13047c043458b8dd219942858d7c898303bc086c67102191266428808b00021264693858b00ee047c260458b80ee4abc95c8d8f023e336224ccc79011611b455c8001008a01dc42880791a7e07dc24c86eb20f64264312858b255e4ae47968793056a47ba2c5c07707f60fc42c583211021162e077810d0ce203ec6c744998c2a01dc043805309324abc260d2e70219126602992ef19b104362c785850b16337c07d8dea81ef354c6ab408b800234fc04580f7021a0094016802b0052126427f8d2e893307dc0fe80eb05c2355c67485f50aa21252086cc791a7e07dc0fe810d0cf6126408b80e52196038c31282b505c21dcc2608f2c893319ec08686090931189626d82210b75126663c8d3f03ee07f46e884f9219604e40758cd5056a0b840298d59010e1c7c3c9410d9a7e31e400580430c4a126426d80d3021a41ec110867b0b7518960228043001631e415a80d1021a42643c98d1e821b18940fd81f90dd61ddc0438089023e076469986030936155408681cf198a076c663462583fa07e402c805700a635bc66a831b021512660228043008e31e40fb80e9022e1894375808700b236e46788d590bca1262312cc79213218946778d570bce08ec1c18dca8c4b31e42f2860919e2356424cd1a51b4903de63c8d3f03ee07f46c58059093203dc04386eb0dda41ec84c87a90c4a1b5c07592c522391b5e26d84f909fe363c8618d868c4b31e469f82b505c21e4c6a740f783ee07f407b449980b234fc0fb81fd022e1264012802d01ca13fc6c34499822e31e469f81f703fa126407290cb01c6136c27f8d8f056a0b846c390c31a9e1dcc260c6e10f25126608b860318f207dc0228d4f0932011c6c392c50c06136c8c984768117000469f808b022e13046c58d9900b21b5c01286248daf3664865866f1b1d18963018c791a7e07dc0228d4f0cde363c27c849981d20ad424c44c1822e34fc2c785850b16047c095867119be37ac865800b021912663c990d10931022e00084c101164bb4304cc7925b9181e1708f2c8b7713e427f8dbc811734fc012802d005619c40fb81fd1b8e022c6af44c1800231e469f81f703fa20f407bc02501ed03ee09c810c81ef00b40158d871a9e022e27f82e101d500060cf808b00de000407b8d7d1ac903de63c819f011601bc0008d3f0c1203dc07d84c1004e32ac3388cba898318140cf8051098231e404386e90cca142c2dd82f321ca362a2ddcc790c0a13048728dda81f7067c02884c11b2632dc6bb8df5004e380a07bc19f0016206c07b8d831ba903de25985ba800318240cf800b1a7e000407b881b192a16ec6ea40f78116067c036806f0c1201442608c7901ee03ec6588d6f1a22009c04386e90cca1b5a07dcc790982067c304808b00de01b407b8ca50c0631e43124001833e022c036806f0c1231e407d800101ef37546bb8d190f3a37ea000c609011603ec0cf80510016130463c80f70e5a1bb404380011906009c01481d90c0e327a07bcc790c12022c07d819f00da01bc07b8d6f1a221b5e8998de081ef067c045806d00de01442608c7901ee009c04386e9219e1b5c33d8d731a2a1e746f846d79a161e546cf40fb904a37942598dd081ef32dc6508ca9198612cc3ce408b8c12067c02884c118f234fc04580f71baa362c66a8cb1014a16ec8bd86e90cca1bdc8c28d6f01f60bbc17a8ddb0c2643a22ddc4bb1ba2129c25c8da91b7103de0cf8051098231e407b84b30c06189430184b318f232743778dac8443179423b40f7833e014400584c118f234fc6c98cb719ba009c6c180870dd2199407b8d1900e635dc0d3c60f0f3d03de69f8cb7033e002c6c184c100a231e401380870dd2433c3ca8dfa811718240cf8051098231e469f83fb07e207e487a8c6d1036021c37586e92132433c402846901160bbc18e8263064201cc07b8d931aba32dc66e8d19044246bc15c80a50dae16ec51d81a7093503de23484c1033e014463c8c6d010e1ba437b90cf21ea180c24d8cd1199a329c68480a501ee069c0d4882100113346260819f00a231e404386e9219e180c24d84690dee1bac1108d4d19a232ac68580a50dae069c07b4d4d98f2180c69f91fd0cf6474c9748cb4900b37546c588050f26356240dd0f5033e002c40d8d4d0966360e64a84b11bc935366ea84bb097237446dc92d125d9325625984ad257e3702045cc7909821824636808b107a43d455e832d159d20f640d8d8b1b2636642ff90e4811701e43048d4d18da43d40cf8051098231e469f861d25a220f440d8d931b0e021c2f286eb20f611dc33184db0b86022a41ec079098231e464a90f5098201e40a4883c9a9b130463c90ea8c1313040cf807918f201c430490ea907b0cb44554609833e01dc6c183f100e20fec18e8051001631e469f8c8b1ab618246bb8d4d1aca32a441e8d6a9ab712f49644609833e01443048d991bea357c65d8dc7107b12e48fe460998da43d40cf80510982182439686ed010e450417d8ab3239a20f425c8d5aa39b) (ReplayFast.packedGroup 6 0xf4c7a34dd18b4206242c884f120511b7636e883c9b9700a40f082972081342662c8bc9040e342241dc393072a01241254839907220ec2ee4dc7878e3d1a6e0cb470792259a6dec653040e0d34205864d0a5a44440ca8b5b0c620d7c7f14db98c622d6a6d6d21508b536a63e986b4998f1d7c3e98ccf1869081e10390b287330dac0114207889e1aa432e865b040e331c3148643073231e45894cc7998e1aa4227865b0cba36a4188839907ee34ac6918d49076e0e845f64da98d52113c1a6865b0cba349c7a3904b1b4a213c1e38832998f09046634623855210840fb85a101c24124175838d04210e6643a8da4840f196c32e865305521084227840b0d520e6431486470b8e09041c983970ad215cc2bd83f706d614f410382e3064a36a2103c6230086081a1ccc52d10ea0aa42108dad209236941b6836b04820bac1cc85fb072e188c02385690af614f4103c207032536b68888d369b53444481c4da588424124830836d0bb9367e43a85dc874b0bf41d282149b33105480390690d69364e2d08210831b1684211818d0f16117c3b486511b1f05e40114d8b868e0d0456146e58dca1d926bec45f1afa083a6c3c433085e29ea6c1c33506822cc26b2c4311ac935f602180e69aef083c22f8043220d35ce399845c9adf0d0466c4d6b84a60cc479c4d65885e2e0265dc1271d11120e1b684008733120c2fd417399760e62003c00702e535760888d5c9abf01cc3e64d5d9d6635665cd80f11539355e10e903b00da043a6a7c0470929353600d81d29a770d1c19a8ad289f313e42964d1980ca13b268ac5a1041e13e47a64d119c463ce4686c06904cd0a7637e873102660a7405a823105d5342e22886be9a130d341af8b610c623d4267fc40b199d26b666789ac99f319742ee4cf5866a42823b9c59d0ee533c6217905899df1b9c22c4ce9884e03841744cdf81de40ea66eccc51471336620590bb0f9e1f741ee86e708b53356224840099a701147624cd1884606323d7c62f0a2a1ebc667c62f0d69333632982fe998f11fc2fd4cc5a0ce41a48034cc387a6117265fc5dd04ca0eda65dc3f505d532de1c682ea996b0b9c17582a906b932c611882c48f4f0da43d34caf8846117a655c41724411dd62548774995307dc94c4ca788164a72652c28923f9328603991fa993f17cc7d64c9d895e3a6264ac4ab22711946006865084df01dc1374c838bc64b0a0d6c5f1035931d602c8cf898db112c9384bdd884648b25abc40f24392ae602d91c0854f089415346d5844a1b52369c2250da51c260ee870893af104c94f4859882e0812234c06b08d1214603191fe907b00dc5ee483580ce4812413c427242506362ce818c904b012c8e1482180ea476a40dc27d23091e560308794900b110c81d47e98dfe43123c5c1f70f151da60fc8768841b1074106424f8bee093a3f0c04d1d8d1f7e03b904e8f57013488c479f88864a223cec4590e664a7a3b9c45f041e02a484147238316084238fc4170e22499c101470782d61bde20b82028daf035493646bb81ae4a1a333c44906d206dc1dc43a78fbe1aec1d387548c4b0f1c22e4607868a1f822ddc1b708920ed22c5c31f064202a4913450b8b42083a27dc0bb040913b62288218849f0114170824e898313b427d859084df1854137821c893300ac2f3904088f3015c2854469898a2d5a17bd07b213211e212fc06702b207b40e9423b8c22197a0d6c3830475022e17d808a833f16cc368410d873e097a07dc4f50c8d03de036811481d717cc01c80fa800303ac000806b098e04344134001800231d469d81ad1a7e043407b82f7033e454c23481fb03fa216442d802288d332bc6e884ab1b790bde07b8d3b035a31e417b84690cf63742234c065199231e40d68d3b01ee0bdc034806700a22bf42348c791a7e12ac2578dbd1ae634542fa90db22a6088c8c28551196a1ca48d48cf485ef362c6c784af15f903de0868d3b035a34fc1fd83f10fca03dc0cf806900ca0c7424c82f71a4d12660328cc885ef01a43f38faf1a4506b663c81fb03fa129c07584cf021a4b946c98dd5035a0bdc6bb822b0e450bde0d69131215a33720d6c06900ca35dc8988cdc821b002c01d819e81f72f741c18fa281ef050c86540eb800231d2045c3a916f9020e38e87070359000603c8c791a7e0fec0fb83f10002022c2539153239a34ec25984bb097232fc2dd8db901d6002c0128043008a1fa46778d571b8e423c19085e719a6014c08f82f513ae03dc0418cff0dd61ba46b590990e0e1854827907f0476425c2aa839d02ce06b468640f783b2076c96340eb88da31e469f81f703fa2ae486580eb1ad604e415a82e10c0a334c6ab879f0056199c3c9408b9a76000469f81f703fa022c42880fb004a00b401585bb01ee03ac2c5860681f7214404580011a7e043417b849901f60bdc23684971572011c9758dbc89330004045810d08da126455c804725ae361a24cc0010116214408682f718f234fc24c858b1bd619c46c744999b0e35ac26080571b0e334c08f8499010d162e2fa91d68933361c667858a85ef34fc2dd80b518f207dc0fe800b00a201dc03880eb2206189417081171ab6355c0438d6b05ee334a086c8510116000463c8d3f07f607dc1f881fd09320434005805100e20c7431284f91916432c0758117056a0b8404388b51a9e)) (q (ReplayFast.packedGroup 6 0x2f865f083d307922bb25f0c98f078e255a50bc07b00fe269a12dcc5919d2113c12d836917c242cc18883b684b733a4354844f2282045c14e837504b6361c933875f18ae081c6cf892d142e475c03e80a11c49367e3888d9e9bab01ec7124d9f8812467c6cf425b889e0bbc3b4821d2076074c0838555216632841898f571e723d1c1d086a10c1a263c3e483d30e5e096a674c29d022e474c6e3835d1e8e3754204845b0ebe33a44e283d3164549ae1b581590721499e22e845b0812475e49683c91411474e08b829d06ba31646ea84512076474c1b48d0b15120eda8e9c40906ba35946fd845b1e721d7c6748cb1a3ae2ff2359c40b0d650a7693391d31b1628a48e992a124d610d414e845b0ebe32c45b052a18812101c4f851d3869a0a7482e926b254210d422d875f0e22474a950c40914514a7632c81131ea54a668c08200a50f0da482584470d5a32fa938c7e1072d49ae14e91ef8d823162658c0b90682101c21287110e7647bc658465d8cba42ca6d2c65d0cb63692933c18124fa0a7614e8c56a0df200483743a581e20e92827d04f09f548be05c8e88a44f08c41c952218c7e1ada90ec65d1a15484e29691111eb9481628a852d1eb947be2cf91eea3ff109459880b9196308040b286b7072e18a465851fd9746094c5fa4dfb88a237ea8fdc3ef05d547be20484fb200e2d6a868c11721a1475e5918253174d474e51484fb1869439612990e495172b4c0788a46853b474c14e834d08162a2c21a91d69517045c3578375040e474c14e835f022e14bc54551d788b61d7c3e98b6121763aac61a4a8b869a3aac54551d3853a0d3420591d7053a045c1af91d2a3b747bc52b51d3822e1abc1ba820723a60a741a6852f23b63ebc33391ef998a27427d7c40b08663eba8edcb530a363d328ebc4351f5d474e14e834d0816474c8e6842f1f5d474e14e8b60a39b331450451cb855e10028afc7110682457a8e3c231072d457e3af845a99bf08bc1cc484f999e2c2a14ec29d0d72213a663c34716252f8669491c6853b0a74427c6af0da10a761a681170d5e0dd41038421053a06046c98531109e10840c08d93151744447a6484f853a1aa466f81f72096102c4278a8b1b0e116a545c29d084206046c9840b198d213e227915f1a150a761a6829c909b41a442c429d8d52045c3578375040e337c14e8433109a199c8258a8b0a3614bc69b484d885e113c35482a90842102c6c3884d109e2f840fc8d0b0a364124329865d0cb60db481c85dd0c520904172915f862640ea14ec4210816116c3af829d06d231b4333871f22bd0a76205845b0ebe1f4c3888763022e1abc1ba820719be0aa42108d9f02ca080c50b8a0913ca185c28d807f078e1ad4314829c9b3f10848d78395045e0db4859865d0cb6367a8e3cd272095337e3578cdf0da133a63e9871108421c7c42c86b507ea33a28e1c6ad055a10028d4c42104820e4a1d2c71b0e8a0e943aa43a7874e0bfa372c6e50261467e0b28202a08706d48cf4e9980ca027266fccdf1d320da4636834d08161d9c6e3845b17ba46a274ccd6519be0d34205845b0ebe1f4c8218eab1d31410e66f9042a3272cc466289faa26318c415082c2a08735941a6840b1f5f464c22d4cdf99be045c1a6913106d231b46e384210816116c3af871f17ba457a6c9c0e11b2533a605a86292085337e66f8117022235641a6835d1d65337e2288cdf022e0d346b286af06ea1ae4103840b19d22e4428d845b0ec61bf4098807f15a53e8e827820299d30d3468590a108a23ebc3298d65069a1d743af87450e221f4c181829f08420d34205811706ba333c7d1922f19d1464e3af8711232547062108401072208fc88051af84820e5a8d4c75f0e2246a2898c42106d244c28d4d1a922be16bc8038b6aa353295c80389d0a34b12cc7fc519396c2401c514518582223aca8afc9d10b5e28c28a0c1fb06d641226f2c1091bc944e611f8185072d0b260c482c89d973b2c93a8fb4a263112c35481f90b7606dc20084ed055601bc0875119840e3032881ceb524ea3cea87ac2531e7543ae39f8714a1cb03c453d50d18222356475a50cb81de13b2862c6850db9430e81d80a91aad42b6200903b212f02bc6ab508f82f20624011504f8e66116a6e3c4310866299235ed2950439081e1038bc918b21af46e3504189aa355a6fdc7cd00de40ea6e3c34d0816342c8148d6508b61d7c3e98ccf0d7e0fb46e3835b2081371e2058d6508b61d7c210871f1bf60d745ee8a091b8e27926fdc4210816359422d875f0e3e1f4c1ae8dd51e8e40bc6fd5041869a3572814c44b0d7d3f8e2e1915e8d7b31645e482070d793ebe74087cd1f5b01cc10c4cd988163a643ee86e721422cc466c8b949d8f0e541c992cd08013a66667904d16b51af635e8e991d8d33a617480b510b233a450489fb1be227927d1cbe5172a37c45854ec786ba37d4762c34d1e8d3a661b483b9076e184c701c073215d37ee20589ad07922f926facbed078e2c4a6f8c253078e3ed2103c207216631626f5c3f507ce0e4a6f2c107004537862e585c907ea0f9c1578395072601246edc1770045374610e905503a536f64c78bf9034629ea684c36d0d11081e62c8bc91b7a196c103834d0d52342432485c70bee0e5c2b485730af62d84662862906be00046ea81790a7a37426eac9e5125a) (ReplayFast.packedGroup 6 0x45c82e92129ad7168c83982dd0d6d31fe6b58be118fe2bda6b5c2a90d4e10841b4844707263b1c16c819a98ff267463f8af70d4e108482585851ad631e2856c85721570a746064ec5859e215c08b835c9d53102470bc16b04050bf613b8f3a859f096c3538421059e0bf48258585000235ae31486b685fb045c16782fd1d8a385c42b8d6b15ee26747548bda9c2f0aa470b806500d20c72762c857053a096c82e8c0715ee045c1a585151a4f14b47a642fd859e0fb422684471a4e0bf46b5cbe11d890bf642b811715ee26745ed82fd1509349e167844f089a215c414c29d1f591d1e0dd9116859f215c12d86a7084234ec6b587471e8e349c14e882906d210041c98395215608fc167819b077241cc85e50ab8842100416883929ad7215c69d8f471052112c2248d6b1f5a4acc82bc3d325593eb660e8ed18b622a126b5c8571a763d1c4148449022e0a745c58a8501e24612414c829053a2f82414cd3b15ee2e2c5ed88291ad534ee69d8af706622e2a766c2671f693aee210823f1f591986309866099d348f47b148578d96096a17ec07b03420f2c77e8ce91c49096e12d82fd10ae110460644fb882e13ea756c291052a09ec7df485784b60bf442b8445181931fe1e58bda90af096c60682fd087e3aec75684431a1a31fc42b4d098a72342275dc2fd088610fc95690e51d5a0d2c7a38f3907423d5a756c46105fb096c17e8c0c9c2f10845458e169cd312ac7344e17a582026217ed0b505f938461b483b49a33019c68c4dd5843a01b481d4d5981322a2c01e82089a473ce475982fb1ea52a2e01d8098934f344464082931921215e128826724ea01cc42b8ad3170225dc532807b0796068470b485786722a2c4d380f114f6215c4a04d1198fa361414b8d9498ff0944133927500e631fc2b68ef898ff0ce463f8a8b95da2a2c7568ecb07463b4263fcd59134f384476582971d99220e93581cd80ce073242bc07b0796391a41ac3f505c50bf612d82fd0842119460647478e8e10842328b8b10ae045c57b83311a523d1c693882906d210041dc8f4710520da40398f4f051a0a5c7928e23047e415c674482984a2344414b8f4e8e8f10842328b8b0842119442b811715ee0cc46b58d291e8e349c79c8bdb04fe0da41da8e2300ce33a40d88dd485fb1d1c4418835134e0bf41b483b906d208ac210811700e6418c857811110524704893823f05960b648ac84011a8234f43348d44905317441b48421036220a4893823f05ae0b2c011915918fd20a621081ed072208fc16b82cb1052008c63fc4010b1a02ca3a3c883106a269c17e811706d20ee40fc8369084206dc67491270596100463b8d2d052e34f217ec369022e2b4c6918a8b148e16c459286a9148e10ec1288325084231fc200829f059a42ac17e8ebb0e8e18bc38f8b0b205e2792691d28f163a16b4592903b1512342a4d3c83504a249d41338073134e348c68690d11ab2383c14b8eb89d5301ec1e58e249a472a2c57691031d520e8c75f49a7934e20d685290ad0d8e42b48c188352562439408b8d2312ee299403d8f2b8796068477e8e2522523caa691cd231e760f2c959c9410b62271a958c6c7255920d68c190ad0d8e4ab42b688349a47094c87248359df2439441a82531a453be65d285af14c920d641a90e504a63cec77c83a31e89439653d8e218b622ffa41ac42121ca4ac40bb883503ae01b47108e1f0596100463b827f1a494ac62108394a1cb0dac0eb806700da4abc710cf3b21ca3ad270fce1f051609fc7914e1f9c4209cc70f52afa55e0a0413f8e2ca55f3d0414b8e20a55b291c2d88b24a3074294856918317da2e6c12986c702263d0c32c8c58a30742b48c1879f163a1b1c954c5ad1649460e08b92a912ee2b4c5c0807b0796460c71241e3882e078c10152a9a5524ab4957898f00f6388471282811c594abe1298e211e760a5c7a052ada15a4aa44ab86c7164a4ab403e8b010b5a15a458e52ad8cb2044c718438d871a1002954c1172307460c0338099001a355a8c1c21900ca460a674c42100ce33a404c5267851a3c8a8e0c4211d8233a611f8ce89993094c1e58e3e98ff31fc66450ad84b6303283ec06703a53eb601d82e29bab108420091c1030a4402441c883155a096c60d86c70b6231aa6d2c00f03a5220e12d888318361084658c44308c9220e441928f18ca32c46cfc5ad18d532c6441825b18360d3c1b4844303f2108408b86a92159220e12d8c1b088610844418464935b01a413648839836110c1a78cb120fa220c4d3c26724ea3eb2441cba718d619640898f42909f00f41cb425b88a6096c62b4623889e369212dd2671b3e096c0fb829d069a188c3ee86e7109e1172311c29d1b3e096c0fb8623109f2f84954904b250e1aa44414623853a096c08b8375040e02841a68d9f081611743b187610dc61c343118dd5109d188e4ab89c7135a269c354844f0c46185c28d86290d054aae23985449b3f499c08b829d06ea081c050835d069a4aac95683d31b3e2c02956c11701420d344ab89a700fe185c72752ab822e0d74762484f8842213c5808d9300fa05940f552a98ffa0f4c41952a583920ee2663c07b00fa2c0212dccc704b54a1e1b491a920961aac94352a3885e0f2422c425b84b6499e35c86d0a3af4a3c4e051d385fa0f7c1d54d9f80fa388a674c03d0721)))) (q (q (q (ReplayFast.packedGroup 6 0x20a435c8e9f1722081c2978d991e9a3b0628d8c269b33113418790a48b770c3405587af10523a7c85591db0b760c4c8594b91861a3032414c30d0da116ee1868883061a3d1c1a08c0c861b096c05584190f5e1134232882906d247048ed830d083202ac3d7844d08ca20a41b485bb23b6096c8e090cb022e4934913807b0c6238bc04c803d072920a63638829083202ac3d7844d022e26dc5c88bed162601ec1e58e2519bb3564084806704312e468ed8b910c5236645144b919052476c12d9183249a489c1e586311ec120a605587af089a096c08b928910522d4e755926d2076285e66c91069053096c66e85ad25491ebe62b8b53105202ac3d7825b221a111c1b4811706be42941318a171722456250bc25b022e108c6ac91c11c46285c7a84b919f5e2d3c4ce8af700f6443408b8f471c460f4c5c8922f141d2d4e41490aa861b0edc0fb830d0c623502414c4190f5e02ac22391e310520da412d8117214a47041ca839304c60c1c02492a71d82100463b8d41142f18c45a9482988321ebc1b4922d0d8e096c8ac85b119b91ebe85688290f5e1ae41ba81172232045c44180a1142e3892856d0ab10531b1c3d7c8290f5e096c08b8f2ba21a220c5f0c35f1e8d220e5f08bdb133a0f2c57b4829953a2fb412d87af015610642208465105216c459289c703420f2c03d86311dfa38947b0909f110520a65a3811712ce2b0c5a98f2a8f5f20a48fa926d016a3aac21180ab04b6110423283250c9a42b42d88a57148e1ebc54a50ad96e22c9462287af882a18c466787af1ec21f6414690aca3eb096c8fa52a5946233145b545bb888e06dc2dd830f043149de15780cb2339493666289e4a44f331449651f596c233145144cdd99ba2dc288bc6170a361a0a886cd8b20de2d3a872c1a503422a9a865c1c5222d41be19e8af6848b06241228396845b08b4115831e9d8f17dc324476b8d5a1daa6e0c5cd0c91360e0e281bf0045357666680730639120e355848299b3010c0228396999b0c8418e861304d9331e22890c298ff002c0874a17942e331c4ab42c9859227c405d8b5a856702bc1594b91951600ec00980e296a7259c03d8ac28dfb41bc1d242c981724432160c19d21950a7668c809a83cb168421182c882671c4480340ab822e0b0409986fd0156114486190728157096c0f28d830dfa0b0409985a30d4e108c08b86b706b60a749408cd120e63d1c05a80ab16a638845c882a1181a101c1d2924d0ebd2e466e08b4e96a70da42248ec6853b04cc16084230b461adc314811703ca096c1ad8d830dfa1a9c0fb8b3117522e2c14e8435080e0e944bb875f0e761f3c63f8b808f9f0da496646fd84b6045c0f28d8306b635721d2c40708b50796365813384b6045c1d28b91067247d41ad813316de306c150829d0862101c22d89c50eba1d14913845103ca31fc5fe41e5a14a1afc1288ccc826747d412d8b9106720e9435482c1084607dc913845120c2375409982a10f9e43946c78cd9180d04ce12d8b4f053a096c19c86b908460dd408b8b4f12ce102c10390a116a61d7c3b187610a3601f43e986fd0e1a04cc0988ccf016a03bc5ad84ed0b420674108816503c9489e08b825b23ea0d6c5c883391ab9363e668842303ee1684755878b0ca2363a5c8c3a50d720b04211825b06ea045c5d38b31068a18c48fa835b17163d441038cd9172234528fac6c7074b0b04211825b074a1b442218465064a2e6c8ed8c570226316415087cf082a07dc21e8c350c62196483b8d451f1e02d48fa80ab24ed363e6c78caea39b1124952486790ce21a401150e583ee414c2d08868874b0b04211825b239a2e6c19592d9082a0e941b486310d6a1f6439f922722610e961d290e4a5b331ac2d88aac874b0a84868832b082a4b6c55783a50c624b6296dc41505420cac3188659074e4b663e886b4a32742ec88f9192a5af19347a852d588920eda966c44923fd4b1e2d68c50a58b01d40e952bda23e1ac266ac36919a9493639d92c507c1360e6c1924d171547fe1c9840104620a7c16151c1872617dc41d5193817a18dc1624715807a064a160ca290e2a109412d91ff2382493496380b905420b0495e9192a5930b1c3a08717200d4af6150841320564af2963c11723fe096c38a91c106b649345a7829d0d822dc47a385b11b82295c2d6928f16d5493619a832b169d47068ff871504b6045c5c58b310812360c05c835b1d1203a42cf86c123822ea43af8256a3ff1b2c38a51c184b62cc420987110e7647fa39cd0eb058d0e9e21e8745074d1c5638a8a2884af10d422d425584ae095492642c188261c3c39c820125860b028c9c41307260e54118816523811c568c991db0e2a315a962c361244e0b0238ac2a101720ce438a51c1a3820802961c165238d464e12d91929723146c5c852bd86c20da43aa843717b5464e8c98ba6a56b411c22d52b3a08e469a958c36925490c0e21e865906054abe0e48218a3fb06741288e109c4310dc21e8bfe874b0e9471051db84b62d8238ad0070e2a1cfc3e551cd96e216c452b51c1a1d60b028c2c4432065460e8e68b46a2b3476c55650d1887610f45574e359c7e38d41468e42a15b1cfc1624ec5a55e389479d82831ebd075e0fa856d03ad31fe1e48f4690af1ccc22c470b8e1607aa167d1fd1631096e12d8857059e3b148568c7f04b6) (ReplayFast.packedGroup 6 0x23fa6ccc0151b312b163198ac48d7b110c35e47e9880a0d0c31887e8a6170d0c1d2521588160d0c318921507494b1e1a18456a4af0f0422b46278c72189a2a3d24b0d22151a7edc40f0405392e72584b909663f6a8f8c26904ce170c8f8426d848e092400585c304d935ae2148d6a89330a3c24c465183ee19425a8c40916a148d62d492c68b7705042dd41ad806a06b21fdc3fb000218a41f482e88ddf018c377458b8666495a116c22d0b15434e213923485db01b41764fb788123eda653c42f194d383e2ae8e0ea06b10d4218842f17050816209820496a3104c5a8404f847e013a6d4c40b1b513ede42b8204836705dc0d94e4d9c9a09d47db4fe98b5216ac2d38aaa9fcf41a485d4fdf80e644527eec71f10b20fd481a4e4f8866434a707c0750945353e009800b01c51a6630a85dc89ff13fc6a741238d32048c707812b1d6d392e7ee84ad1fbd05ce0b9848e9c93393c72484ab1c953f3e19a834116651e867e78e4d1f6e3fa43d08fe6a6130fb41f18392a60716d485c845ca437006c00780e6a407138c747514d82ba064a720c271050e3902688c5a30d6d269e4d38d10a1fb33648824fbf883243f25a8c41716a13ee61b5817d072938e629b8e3899ab07e466a479d88261e727d3d1d905ae141271fc0df02e614124d3c9a705220a546d74ab79c7e2ada7ccc4090409095e20582569f2f016464a41b38a7606ca46cc8d91efd3ab67ae8f7f052e38aa74cd09d0db20e5a565cacb091d05ce02681729c87109435b4acb884606240238208825304a45654e3f9d5a390c13e82931c7d390e7568e4304f2396273fc42319be0e541c98229211d38f606980229c730dac8a64b858bee480a0d9c36b03652b36219845a91e71f842a941238d32047c0918e2a91b338ac25c8f6a85fb0bf4793410b801a002c0854331959a23641a3833117092366479832f11b12b364598acd066a2bc26edc0431bb5387e210921a9c1b17d42464d4f8bea353a4f9c03d1bb6027a027c185009d04762048407081627ca08cce1f023a3a3c08c8e2a823b04740908e0c9c6f01ac71ac03f0139387e75b8e7f024e383a34cceb30d323d3265dc03f1d311be635483690df12cb65968e1f197609dc1478e34997738dc1418f96965b2cb465d8273051638d265dcfbf04ea3962596cfa71f3209fc71c41738842011c0258172825304a474781251c5504a6094812b1c192b2e7a68cbb1c452ade55b8fb51f720a5c71e4ab7956e393c1408e46956f0a0c13f8fd0915701b40378e10867b22ac19e48d7884607dc1ccd0610732100217ac2f505e23d0a461d04708b90cf619e88c326122ada19ecb2d15960cf446b48aba60622aa95ac40b256a1aca285c0d70a15329e1e48ca6a6130c9c19588b0a60f15fc0b148af87a60f2445753058f0216d2455c8ab11820cec456530386820cd41a38ab28dcb1b9422e4d4d80263532455c329065e22aa461c331064e230a980c59d104d4bfe4eb873307494bf621a8433155d1c6e05f86330e354bee319873ca4670ba40249232a4d319642099268837706ec13183baa1cb449490682088307060c1084dbda1ca36f297cc59d041d096e12d8aed15be0f0457b52f781b605fc1044e158d2205c470a4c7f801a31fa97ac20720f93bbe01f80989dd7006c00a810a9dcf3bac77782771dcd3a9e2968ea6a5e70f3452352ef8b4205fc97752f188160f049258d93a08e435210ac4271b2506860d08214a1eb492c62547238b3a109c06d8722945f05a451747ab878643d2358d25d224a1eac906830c856f103415b837f06ee1ac2977c0dd04154bb620586b4a5d70a8420683e0a5d349f494b8196a5cf15a429852e58fa6333a971cdb9188618cc5b74db98c5e36e2970c3cf1ae62d5a872d0e5136d4b7e214840088fb02c42cc850908fa141a96ec5f70c8d4b6e00d8015021d11f623e852e89f7105c27d438582ca0e1296cc3c117d948961a69224a59b1a440b68386a09f10248274a2f82da28ba957c411199d4a9e855906924954a961e7885716ad33be8ac8ceea53f45643af524d98b219645cd522f86de0ee2916c42f086a2ffa913c5af18cd43ae22492ae8e374944875929e842b10e43a6871b0756085412880ef063947d61e08bfea2b3105c8ac475986260d6a18cc40105670c6415942ff84a20bfa36fc16702de1b7a358c7590fba1ac2182c5f70609476e131831ca3970ec418e518386de1002182c03f04990c0618283dd0601456638887d304060e048d350ab881e05c41014f2b885e1162774c03d032113ee27d9069199d33762d68bd08d2b0134774425b84b62ebc1e68bda84b70f0c1e38bb6840f003c00a80988157096c10380ab0b461a545c8c36919b90bf617e8f5e8157096c103869506d202ac164c59f19b902ae103842501561a54223811704b61a9c1b482c9008a038c0fe8b90808b011402183908593096c08b82c90a5a444474746998242388a34ac11704b642ac8ac8f2a8b7b1a642de8694a15742ac8acc6cb040d2e468e58b90a233101c1614cf98cb633e26d2c8291b4a039a886c1c509d942b6309865e9f5f101c1634d998016064a66ec42523821ada643c39500920e4a5c8cc87072920a6009800b01cd1ebe212819a8b7700ec8db4587889a3372186c5990a12161c2a9420798ae02ac3d7825b06ea045c18685bb221a)) (q (ReplayFast.packedGroup 6 0x1a9c35483f90b72133c368857308a631ec6fb8df9192236bc6398d79076e09fc28083a10e562bbc57587530d220f5263dc1b318f61ab435490ad1a8931ee6e684cf036600146428c7b221e36cc6388d7e990b35b46388da298f70bbc6928c71190211e414186650f464c92639c6ad0d5242b2638c0630fa9198635686a906221982574c13d19751ee601f84cf077906ce69e86a70d5216e436881b30f712b3e1f583f308c91ee63348d4083670fac1f981b28e9f3b1c6a04705899e07cc04f461b828e0282280c27f21fd11a632c8c2a811716342c185031aa61402002cd3d000a022c13ccd35096631da0d9cec708c903ee8708c8d0966374a045c005011603ec6eb806900ce11a468940fb81f61a54045806700d206cc130c4ab1a7906ce1f983f91b8635b468782611b4503ee00284a7036609e430d80fb0d2f001c84e461b8366001434b85f90c351a5e0028279213e06cc01f84a70b1a160c12582d70a0e427430dd32f1bad03ee99780fa8bd34cbc69e4279800a022c0d983f307fa0194034831d0d52044c13c8dd31b1a19cc6ee427987e60ff418e86a9022617a41f983fd063a3654354811304f235d43398d7e84f31aa4089827919b619cc67042798d52044c6fb82f1159e09e43398daa8bd312bc99841b3800a129c1fe83eb036602840a181471a6a34f42558d310fc21f9417444699ae20fcc1fc8da704c30a041cf83b515d106ce1f583f903e60e52045c03f0116172412684a707d60fe464c40fb9b8612a46f3408b894e00fc04e808b00360fac1fc822922c603ec9238395048d03ee01f84a70b1a0ff404e808b22c60fac1fc80b302760e542f4408b807e129c1fc8589045203ea002c4a707fa16341fc8589045211b40028261007e38dc035808b028204ec05980fb81f6008a045c4a7000a098401f806b013e38dc23683fd0b1a08a40458469027a02cc01185e90366468a2f4c3fd07d6091c12685f705d103ee1de916302c5022e0458d311a7a4ca430893492661001604584a701f6370c84e8323191e001c6f980050bd237e2191d3410fc1001e2c68583191e4c6c283400581f6022c6e185f9094e1f1465c8027265218446fb916f1be6186c3f082290d3235e41118dfd23b214fc84e84db0bfa1a541ba82b5104a33ec6fc86850d2e1ed43de80050f321c1403e8006800b1ed43dc87990dea001406040fb8116129c25d83230c2e03ea250c077257103ee24b8229094217e434a932923b21a641ba86110a7e31c407d8ded1c0e381434286970f6a199424fd133093e347207dc2290bf21a6424b86690ce203ec647874f1b6131c699c86691afd128699b8dc90cd219c46e28ec71b110c8e24b8ddf1b9909860458c852652184464b84a7192219bc64693290c22325c3f085f919220ff41f5916f0f8a4cd4174408b88da1ab41fe86ab07e60fe41148d3d0972098434c85dd0c22128403a807100d631cc1df832318e231ec64d808b192d128669e84b90452098434c84a7096a128463d86ab0d5a11b42ee8611192e326c64683f307f2127c63983bf07524cd418fcc9718f60ff41f9831f18fa09f49a744a184521aac356846d0bba17f434c83fd0b1a0fe42c4803f1c6e092c1de916302c6008c92380b3027604f48d18d911aea345c67b8dab0aaa09f42504c99a2c60e52130cd3d0972129c2fb85c30bca119c1cd915700a201d403b806b18e631ec6498c9918e2181499b8c970c360bec64d82230d0a0ea42e0872f04c127ce1fe858d07f2162409e81430166008c4f983bd02c54d3e1798ac8a3c301540ef91e0a0eb41d441e46dd8d0a1b723bcc02d0ef11a6635686ab08da1a629a6d1d9269715441ca40fb8d5a1a9c6cb80fb1b214d2633d866f1b354d1e992914ba0ea452a9a2c4ab10794d0e35686a70cf619dc64680fb1925452e2f284b92295377e2f085e31c0237bc8b78ddea6834ca46ca86111bee4d0465c82e10cda37ca9a0d3290c2237dc6ca83fd07d602d4174916f0ce6379a679c15903de074a3a7cec71a0235c46ec80570bc2378c3ea84a723b21544679874f1bbd340699486111a02381c99fc6691f2134069948611267e35fc4128d010e9e381299fc4730cd219bc99c882519fa1d3c700533d80ea157425f9094a677009c093808688ef138c23b53399aea35b46b8916f1af53b1e35686a71d8d4cde35686a904754cd635686a70cd2324c763c2d91d8d478625c91e0a26f44dc99248258bf22092999c55d240d4cb69968d88a66336443388deca65f4cbc25784b51b754cbe6e984ab1b7d45c62639170a6531ab4355822908d617e42ee4e9d88da1ab43558229265217742fe86111d3a4cb63388dc8a65719c46ff53298bee4ca430286771af54ca633b8fab1c0137362f285e31b994c9e15d90c880bb01748be4e3580d238d2485c6330c62242a992c5e509564472991c41d04111b761c086dca36316648d88552a3970fd48e550b9a1723caa311c6a90c4517c6221821c847b00d42f8823ca643108482491c30cc5459e033803d22cd4c7e06b8504a63b04fc297531b85ae1f8298cc05704f6021a87cc60f21f14c5e1ce89ac90a30bbc4285315807208f2989c3c707922542988c40b1f454c3e035809e9f37107497c427584ea38ec72d82731c8909d613a828b04fe3e6a13acfa904ea3f02986c29105163e7a47fc5170a3a) (ReplayFast.packedGroup 6 0x1a6442d44e5999e18bc27245d990b6105c2ec86990aee15ec2b987fd0fe621fa412c5b720a51fce70b816b0e571c4c3c485448d3315a43ba45d990b61cac28685d90fe61a643ba856310d91fce286856f104a218a34cc87f10d2166434c45d98e56216c28684170bae17442e485d908d64a9c2bb85690af61dd443487d50ffa1fcc70b4839886a1162412c5930d311fce38c87dd103a419c314908b10711f563f980ab108d13862708f6e8eeb169c438474f8a222182395c4df09ba1a5a356d06910391a9638887d30dee15048d3469988de11ac94985030c5202d434bc84d103919862a0847a8c97170c2e6864a8c9f05b40b489e28bd72b744ec816b1295174e02981210976021a24fc665219e47148bf44979c96392223bc41520990c8e20e8772849717ac125431f8a223082045c0611e9e0a347a3406185120a147af40078d4e1aa4368400580c21a541f583f9000a13249a640058116379c0458def0bc6022c03093290bfa1a542fc800507d60fe41ca88250aa2374c8f290db000e32344d380592215022e030869507d60fe49a5808a8367105c82c881c811701842fc90db011504ae64d83a1063d022e045812b00c206cc1918dd68367022c09581b30cf636320d9c061265218449a4408b8256022c03085f90452323c6ec8c931b621a646808df282571434030849f0366018409586ad08d61aac2fc90f1134e4d240458df31bee354c2e98cb883671ab4030846b0d5617e409590f126923242095c0610bf204ac63e9343192104ae04580050256125c33d867308ee37fc6bf81b31aa6193c013914888ef018499485fd000a1aa46f98d791aa632e4013912b08ed125e0958059011600143548d971ace354c65680271b2a4d2424b80870dd2199442881128257022c09581271b2e354c656464f995a3a8c65e449f800e47942b986968367366c13d8d7e81171434030808b036619d43ba449780f2269a0d9c0070ae64792045c0610a1a1a5c69e867b1a5101860d98d4100c214340458496836734f433a80619a7a127c69c81b300c108ee0338f0c80c3018469a86ad0d52193c11d8c968c9f13148cb8d448367127c69c80610c9e37740d985e100c2001433b8d8d0cc235c402b8da70faa378a327c49f266e351224fcd390cd206ca13ec2f308f106ce03081b31b7637647638d8d1bae09f43388ddc84fb127c6448b85056a354c65980331bae17947638d8d000a125c26d82210eda41ec37a87a5256e335c5448d7104fa0be224fcd53196600cc6eb8ec71b1a001435686a9024a19c46ee8497215a136c6b882210d4a4c620d9c0050d5a1aac114846d0366370c6f98d530bee3b1c65c86990bba36540198d790bfa18446fb82f308ee324401f806b098a38dc4f9824c88ef09ec092805723924c620d9c6ad0d5208ec3a781b288d313140a38e36836708a40d984690d3217dc84484c515cd11a6694827d1a4906ce9968005045206cc234932b0bee1a6474e44698bca00148ee8d9a836700143d2907b0366365c6a98cad0066088426d849683671e8c33282290ce237fc2fb86991afe127c703406188ee193c23481b30116125c0308df30e561dd633c8d948e57125c6f986611af217ac00286a920d643ec6698777197241ec12540618c9e1cac33081b30116125c03086751af60a046d8472b8c9e1cac35683fd07e61aa432f81130c260c72395c06115121cac6b382931ad11cae030827d05023612327cd450366022c33584970cde37ca09ac135151511a66e181b31b7e022c33d8d8908d219d46e244698d5a1a9c2fb82d90c9d02662348b8e80c334c404c806102ca06cc04585830d4e16242a9872b0cea37bc2a08b1b0c5e2c22395cde71bf213742a08b08813306cc04586ad0d4e026496e8de8813306cc04580991be6125e35686a725b902660308005193a4c9483a8aea80c306cc0458005013211dc03084df0ee9018623b872b013206cc045800515b62bac29f84970ae6018224bc49719264d1c6f94497800a354c637849719712bae7008d5319812b6e26e87758ae62bea24bd14b22e5026604c8477836634e2125c03308ed02663958aeb09be137404c8061160232e463780590eea4c92030d16700c1026626e84df009206cc24b84d103e62bbc04c90bd00c32c04651806115b5026626f84dd0092092c04c805115b62c066a98d4095b7325465c424b8092160c56d85c9104e092a577c0490b0648340518197104e081a575c1b301162c1a56dc3eb0b06024473f80c3041d1cae39585830b12154a395c1b3011633dc56d81b3092e00141f586a707f2340c1ca872b049a00fc2684adb87d6160c35383f90b1217dc1ca8cfd1a06154c26e8b09161a1a4456d4ae799260a546cb47539a4a0a04696425f873a155412f41b395ce133c69e81b31b9e1d4c7cb8c9a8f731e8c86787b895cf34f40d980050d5216e457387539b6e0a5c140829319361d4c6c04ae7960a16a458047b98c0631d2014c059005207840444753899e38d40a38d288e572c0c57f869115b1140610381968367001435686a9036614043958dc91b9a42b4642472b8a0206cc00283eb07e61a9c3548d450b721b4423286611a5a17946388d248a0314040d98497000a0fcc1fc85891bee36bc39587b91a36157c1dc8bde8e5736bc1f983f9192231cc6bc83b704fe2b9a280c1b307e6))) (q (q (ReplayFast.packedGroup 6 0x126600281d91a6a348424c8c7684f3162469e90890b7609e41f983f900d22f0c0f891890c3617a22ddc5bb00d2422400385b90af246442f4400787d60fcc23280068b7734f484486a70d5203ec2dc8acf0da1163669a84af1a711626844822b000a0ff42c683eb0d4e1aa41fc8589072625441878ad900d216ec8b180b312fa1df44d38b1a8efb00448c480410ef92b6669e9089000a0fac35386a9134e03ec8938afc934f16e4368926f0a5d254684483eb07e61a9c35484651602269c368800507f20fac1c98d3d0d4e16e42bc857101f6254457f8ad90e9e2c0a580c3f307d6119400283f9072601a48b1897d000a0ff42c683eb0b061a9c35486d10b7215e404f804100760b8c2818b01166a35025e1c3b904cd0bde0ac81ed007a0bda5dfc75315f92e161e08f2a967b2e146964b35967a18c43178b34967b2f0c3198b3c971f00f4033815903a615840cb4b8586fe351a50cc0051b0a35441bf8d9c92fb00144be8d551ac20e04675497d9b6a0dfc1c18cec927330bc50c8bbf254e30b20d4c1dd12fa24e40d48984963717a45dc4b09a5d61d7a582c0050bce178c6b04b01800a0ff42c683eb0b061a9c2818ea095df315432c8b98915700f403381ed013505760ae905503fb0f8c22f40458022111c1548369209645040fe83fb008a008c45591da95d70fd41f3839095cf08cc1624add8022031c71e4adb8022033c8a349f39dfa38940ed8ed88c9f395472c84af1cad17ae32785ea93c700442fb92ca8bb7003c2ed431f8a2e0c7a4d6c3cd0676117247fc405249122061a083a490ff0414946487b8a3a21d61a6930290e31d94434c78110c314742da485d85520d441904855880a0f3c22c4019889a485a008c011003120e6204883885eb03bc17a484986aa4192419c34f05c5206621f875085f73d147c982fb1d7d0bd617a8d228feb035417142878826385a142c2851f3e3ea41488e3a850b0a1472d82871fa50a1698682851ca1004600887f4826704cc3c748158af614ba403c2811e5d1ffe1468f408ff3107491147f58b5221ea3f7c4af0976397a3bacf2d1c8239323a7c16d0a8d1c6e7fc8ff109563fd22f6c64916ad175e20d8cb089bb137c26e8e928b9310c422d45419ed6480c7c0447188261c6a236c41d08c90046363801110a911ae3318d0a84c3041474f40118eea20542e4846d08e215942b4855f0d82072423580110a82145c2da878f0e22175c13088068baf17b4813446b902a15a435488330e9e11c4236855f03921b042e485b30b6a1e5c373852708d621243fc86a510b911ae430846d08d63dac7ba84ab1efd00463ff80110fe91746972875e8b931fbc2e4856d0b56169c40c45c98bae174474f85c91a15216e28888fe8fdf2054228857b0b6614bc236846b043a07c43f7885b0a3a21a473784ab10db12cc730486988da11ac7ff85092021219e1e982fc8e17385c0b5870a90c708cc07c48158b562052419c1f70b42414a2a9c5990aa520be0028f0a904b08cc19d8f9c86330dcc18c480f85420cb465542118b42035c108480b88560842404c41924891ff622892888fe7168493d47e7884a0e523eac36908960ee2399c4ad1c591c9e2288d568e07102c92046ff88221bfc92542038e66080a352c40b25450ed61b4843f0769192683c85b48bdb0044440816b0ffd006600c88748bb3112c85245c9820a198a2a0c85d0022202a23dc5ed264d0f5604683a10e4e0f52237c44d2511098636386c10ad22024407880b0a2e0f2420590b90b6901868d982208043113481d40198aee216c2368018802311b42ec80110033006401088251a6612a43f9402188da098469a401d8b6e164200cc46b1a6234bc41240118bb2129c2e885c908da0064008846b10c61f9c00e8d311ed23dac7b684b31c4e11bc01085b50f1e1c443e986f7234e00bc23d81d903e23d6477f87091e7a027478589ad028e3ca41ce8f4900c20f5a23dc0190022027a010c01d08d611b47b485d910c63db42598e271ed600843ea81471e9211ac7ac82931065008600e846b08da3da42ec8f6d0966389c0ff8375254e21fc010847b1db50086010801103e6064223dc1690aea1ff2237c01d08d611b47b485d910c63db42598e271ed6129c00c88591d1a1c4438c81430f1e1f748b485b5234e3b6c3ea83811eb100762ec8863094e00642a084ad09563dfc7168f5f003a02d40a1885922d21c4438c8ee10f1e1f742da91a707021f5200ec5d90a8212ac43184a7095a38b47af86af00420064008801d1d2200cc417864922d2431c04d8ee11e0a07640ab847b0f1e16d43ea8867254e11bc43f447b8d4a4564381847a8c931764431854109563a442568e2d1efe1abc2eb85c9028e3d3c43482b5057a19247c448698bb215042558863095a38b47bf813d1d72051c7a786af1d2220bc01992b70dea1db423d878f0b6a21d223dc7d30d4a469c2f7847a905f175c2e484db09c6191c7c445418bb2129c23688631eea3ddc25c8e2908da00640088f5b1ef6027404f9163028e15d476e8f4b0a820a4c41748638bb22186236846b10c23da42578f6c90c312a425a8f768a1312e4734446f88de11ac23885990aa614240b286290d5b1ab437b48519fce275a426c34d08b9211e112822707c11a6619b90a08bb31a6443a85d90fe716e469b8d3910491c7e1b4871e8d33) (ReplayFast.packedGroup 6 0xbde33d8f8c827b183c1388143027a3a5c75f82b900622ae439490990f263e3212fc60f00c60bdc394877722fe097c87c49e9852e38ca4f3d1ad1f263d9c1468f37213e4cfa4efc66f1f25152e57f8ee489e70dc41dc44e988563442248c491092613cc274854b0b2113fe2a884fe907b003c00581d28f2b1e5489f883c93b300fc8c348c3882a0d0c46186b4939707ec1fe83fa86434864190495b8b4e2c42190c44706a24a6c154831d04c62cd463989cb07f6100420d8af514860c842d586c516250c86223835125360aa418e826318e60c844ad85b113d1256e2d88433088e0d4494d82a9063a098c4e583fb10ba32141328ae3160a256c0a4906d20d6024c2dd882f05cd272e223835125360aa418e8263166a31cc1fe81fb0802106c20180d1018a036405a8321190a32ac4ec89cb0f360ee24e5ca49139632ec52049d995e6276457089e70866111c5828af912b127664ec862f160d27665798433088e1a5c4ef89d9199e1f74373885512462be60d883b895e72be457989db197718bc34b4c73888e0d44154831d18e6217259ac44707ca0dbc1b883fd166932ae22382a9063a098c353842919560ff40fd9182995710a4353844705520fec8548b34990b1084642410d887a32aa02fc05f02191bf619486fc99731b5c86942d1800a0b42330c00523d900de01b866099670a5c8f04705807a1c12284c4b50a1132761f691ca90570cb464e423b807a08ea2cac82b0b29187e21f90a480bb12bc02e45f38b3e4882278c5f3262908f61c1823c898b13c430f42b7898a465a12ac2bf056d088e1118254995b37546e8418d9d560632655c32d24d10436140810c994735346d246fd88621bf20b9ce0d02e5327e16c8fa6993b10548984acb99a22b2a344c3710d1122062198880985b08746168e9e99371a9c96f47f5889e1002390c4270fe90bd6018872121910bce17a8d231d7a0bcc7584c99a0b63d1264bc87108b5324e2048fa2959f102456745c18d1e1a2c2e04c91a0ce0d0c46147ff8866485215ecd0b062613b215dc7ff1d260af474382bb1d11215e1b192cc90174acc22c439f8812215c754437d854219641d3422f8b46202a115c22b045e0df4788422f87520e7c7da422b9fb20e7c789401f8542435a00bc22b002e007c11781cf25aa074a647c7d90fba1cfc3738faf07ba115a646c3eb08bd27d62bb8492905707dc353842b20c1201e2d585b118b108a6114882a8fff0af479882b91ea10af615f82bd1e4908a64fa82290456201c11582730ffd201e4038f2293eb08ac11482fc8643111c154832103ee109c200836f06e2278c06480db0045242e3a98e9e9203145c48048cf817a02ec4fa48c79216231c31788ce9913147444645bb864216ec18e49038156240a3b8c3a30ee132161b4804501cb00141c940138026002c0724c2f8026002c6174c8181763eda313c43106524bfa158c2b10c4d31f628c85b498f71134082821898ef18dc59e4c75889a0b7a637c32921a930be3c28101043530b607e8010978710742cb92091786117a5efd03b1baa17725e1c5f115fe20125dfc0b925912cf62058dac840b102405c915f0409278e15489e2966b0aa442e835113c70c7482f89e305c520e6204820310712c6e21a8b05880a4a9216fd03b00220872168c2d105be10021cfc3a3073e3eea1becf1307423c3a0d4c37d03512c0615e80c095ff02a4021801095b340ec1f1820e8b1b17341b485cf0b8616322cac5950856117c9049297207608740548010959f05a41e78d73040118260298608959301c484a4ac7903643bc90041219f0e3afc0908e329433102c1a48acc8ee31e542ab87708c3f187c05684d88023004481e432380220c8a35ec0110d79269e0088e7e92fb004466f439980220e6246bc01111ad25460088dda90830044847479b8022360a3c2c01120851df60088cf88ee700446c7418d802206323a9c0111bc9188e00886228bd3004494345dd80221dca116c011045916ee00892ca8b1b004465f458980224a5224cc01121050ff6008924685db004417643f9802244021eac01121e10dfe00885dc8047004401142a38c0a015c2f3828b00560a8c8bf837f01120f1475782f886ff179c8a142a38c0a179c14590e684f301ac8cc423782b207bc2ae92c500ea44542248821214a04ae2a881ef0f0903ee2a890a2800f08dc24c8d3d04f21d4c00283eb07e60fe41db82a3000e349407d806522c60e446738d211a5a4aec6a540fb81f647e409584bb266104ae1fc83f3076e04ac64040078b7209e469e8499046e001c151c2a30b724c72151cd251a5a351c2c68d3900e212ec63b813b22e245a4683870919cd08de69e82790ea60ff41f983f9076e08dc18e8d251a5a00141fc83eb07260a8c56a8ac914320bc466542a3800a0e846d08d631c12338c1bf82f1158d08de3a98005046e114c6928d211a5a332c6a58b3d00b60f5211bc325160a00141fc83eb07260fcc1db87530d4e1aa46928d211a5a332c6a58d470446181459e805b07421a140468bab10822ec45d9872904ae42643cd875f23a208dc151873b00621f2a24ccd3d177e09e624c8279000a0fe41f5839112fa2ee224cc00507d60fe48c683931a7a162424c9089000a449c69a8d211a622cf464f4499a1120fcc1fc804b0aa2124c2e18499214600540ac83b9210d)) (q (ReplayFast.packedGroup 6 0x1e9483d822109b6047c7ab81450a55047e3d486ed0f4619940418f7d004e3dcc0098e33005a3e343048ebf23f20e6c7c9861504fa3d12042cf8d004e3dcc0098e33005a1e9483d822109b61ea437680831efa3bdc8bd8f871d7e0e6c30a8f4500ae021c08b852a8107009c7b980131c663e5c7c640638ba63afc8fc89de8073009c7b98f8d0bca447430c8f7d006b3e34302827880533e340138c951ee5004e57e8f8d00263cdc1468f668027004c7a28f8d005204f47ab40299c6a3e348d6808280273e3400982811ecd004e0098f37004e3dcc7c680291f22427c7ab80351d7e179440d86650f460be201ac0291f22004c79b909f1eae0bdc5748f868053004c79b803f1f1a009c7b986770cea3d5c7c38469028e186c7be809d005241ec1258e9705ae20a46a78eab048d00a6031877722f9004e7c6827700261e9403b4013806a3df403580131eae009c7b980391f1a09dc83d909904421e4c26d82b5010a1e8c332811f1f22192c0148f871dee3a5c01d8141013900a612882b707363afc02d8028823f3e3413b80271ee600e484c879320f618cc11040859f1a01de0138f730bca0be202fc0271ee63e3413b85e50ef647da01ac0271ee63e3413b91371f1a018c8be40299e8a3e4c17d91ce804f3e340138e33099a00d2013cf8d00be3d140148f7d006a129c03c80771f0e009c03780731ece3afc0908f0900ba438c4164077899200d202fc2830c0a00d42538f951f561e8c86784a721f612fc7be402980ee017a013c0851eae0a5402f8f7d00b2180c01a84a700523a5c013812503b6021a014c02909fe047a08dc2971ecd021604290631f25021601a84c90511017e01a84bd1f0e277c01a84bd1f0e418c33d8f56806b00a40258f950bc600d47b3805f010a38cc08d8f370056474484c87a5030e490c7c886691f2606b488e8f7d00ee46520d6c4b309763df42508f86830f1544014411b805215448ec408580be4634014405f80523e547b385e31e8a15448ec8f370236017c1518f091c6607b4042411b805215448ec8f371e8a3d9c01a8f95023638cc259802b1efa474411b871d1e1219948dd411b9e8a00a42a891d91e6e004c7ab804b24863e447b3803503e6021478491bb0e52426411c8e9702820282042c04b0926172c0ac80670046012c36c8651217900d67b3802900960a5c14682811c663cdc7a289d90bf247640c3824c805300d47be8029035a3c2408d8f67010a3d5c7c68ee51f2a372c3848e331e8a01048d691b701073e4c0a38288805300d47be80831ece3e3477284a7099a38cc14b802903b71bb43d48fab1f2906b608d80351efa3d9c7c68ee51b96462471940359ece3e347728d49097e00d479b86611e8a3e543848157a6663c2201ac4bf1ece02147ab8f8d1dca00d414681571c6601047ca81ad1e121c240ee8f4507ae185498b41ada18e383c0a3861113be3e1a0abc0831ece3e340ab8f45035a0a8a0abc4bf2111020e7b380851eae3e347728d490c0618142ff8f7d1e8a3e4c25f866110421f7c8d683111e6e3c242aa8e3320fe42fc02a81db02ae0e7404141ad894e3e3413b8251010a3d5c02b84b309763df47c38293001a002c95c81ad0e3a199412e82ef22a20bea0d6c1ad1dc90a4e0428f571a92352c6ad8f9105260ad415f8e970f8a13dc0a285c323d620a485b854f0ab2128a149cd5b1f223e3413b8ee5006a35246a587930e3a199412e82ef05260ae63348f928527184433185c509210a263378f8684f342247a241a78cea3e1a09ec2931ecd02167c681a71f1a021479b811f009a4afa08dcf8d0bc63e52042c0851d7e004c7a28f8d151204f2042cf8d0236021471984cb034d021608d84a7010a3cdc7c682891dca00d430486eb213206b60d68f9484e319dc7c6411b810a3cdc7c682711c66014c33b8f9122a63a5c652811b0ce212cc0058f93232a3df2138c041023609c474b411b8512179c08d80a505720bd433b84db22aa3e42138d153023d02167c68ee5010a00bc74b8d53023f19dc7c840858bf201347c68d49010a38cc08f8069105e184c09e411f810a38cc2fc8f8d1e8a206c394872d0de61dec08f8f7d00ba3e1c26587e5213a1f147c884db1d2e046c0528b00823f3e3413c8611027902167c68ee5010a07847b3408584e2021423c8f7c810b09c4253829524021ba48678ac71e8a047c03c85f901de0c9433b808500ba3e447c98f8725a2187430984f505c2197c32381490d8614b2138c29524021ba48678ac71e8a42748448f7d0cee01747c884f51f0d04e615b813c80270bdc7c381391c66004c7be82b71f1a04f63388f9282733e3409e8f7300263df433b81390ce23e441778c8b1f2504f602b80131efa09c47c6813d226a206c7c98ebf23f211e625e81a78cf63e1a09ec02b0e52199484c8a4325a611ec2538e9722a63e4209cc05704e212e423c86651485004e7c6813905ee3e1c00992d322f21c7209ccf8d0c1e09c425384b3095e12ac7198f871ee604f40098041013a4b4c032871d1d7e199455c40139f1a3a5c09c84a7096612ac7198f73027a00ec27b809d002620a48f5859d084e154422f41399d2e183c0318271148238cc0158a430cca069c23c8ebf05de04e4054810f00da3c2424f86ef0111290e01585e70dd21c740438345219129062f38271227a199474d881b1d7d) (q (ReplayFast.packedGroup 6 0x289a3b9c44308d91d4e363872a8e5b33145af472b8b523152394cc5106e316ac54d42d1a0be0b8c4f1837105a11c2693a826700e646f230fc8191fbe187a380d067208e0c0a021c5972412117c02186f388920c8c054903a8ddf49f415b90728ddb4c143ed461d82be16fe03981d28ac70d3c7df44dd88160cdc0ca432f8e9a1d14217832f04a6474a15ec56310f2187443584dd057a1fec37687fd0b7d137626e8852873b0e746fd822a8c3b15942dfc61d0b7d1bb6376881289bb1b1c26e46ed8b5616fa26ec56310f10af626e82bc8a67181481d44e59a1614cc27284ec8dd318bc361c3371679127e221849f10091af60ed82188d6f049410c46b3819603740114665848e41ca330c3cf0cbf18c4461464b88a20ae230ec5a710dd179e3f980d70b424bbc0ba860881d703ac945817f02ea18121f9c5330b3a07dc10d903b15b204941f991768b1b109c91440eb83724a2494580eb07da0f8c080845f260e091a24cc6050436126456c42bd857a158e2d485be89cb157c2b191f8897b2014221907324fa127e15b821c8933030c092446788a24ac215ec80d0bce163443c849f10ee126415e887308ce144427244678b5612f4409885f08ce40bc3fe928f0fd61f8c3f6854b8c62329a233d1450ba6071c0c6884308ce21aa25ec865102e1fc42e9854b10f90af625e85bf10de187415e887119ea20fa15ec40b0a3a16d43c787970fa61b9c976885f0c5218c41a6883708b6109c070842f20be212c0e482bc8c3b16ac409461ba1760ca46c946198a7607040bc91b88c2b109c104460f8c0a086a304cad90c0b040407e802288f3113423c45ff835a45122f4c1012509179e2d385be8bbb04dc91145d38a9e3a7a2e5c12122c1153e080854e84bf1074221825e8b7f1264439458d8d8221e22c4d14520e649f415b8e9e8ab30d548f144d389a603b22a7c0fd02421fca2a5c50b08ce108c4224499893216b42b3886e8a87109c81680c908be036c144446788ce492c348854289cb119c272452b88120f3c8c08b5689ff0d3482744f787920e7a272c40b09c913862cb8427205a0adc22f44bd881612f226ec467099705ac3958ea8897f0da48e644bd88ce145427244a586d231b2114c3510451128e1a684a18c5e2cf224fc6c710a512663628878892318bc40e447b883243da23cc157043111a62da870125210ff66318c6b14724a9c5eb43d79eb23d7c2558f5a80c7102c67886b280bf017c031437f82ea091a046c27301190c8e0ed821c8607101c963415d83ee05742c842fb8c921c1a17cc903177906460118191032e032497c42f7884e083a176c3c306c6493a16fc2df05da24a40b889a485db05a40b68a1485bf27fc4c0816b17750b761c190c4845308a465542bf8452272a15cc22918590ade1148afe852708a46174289845231d213ec22905bd09e6114890a84e308a42c6425f84522f7a127c229178501161148044848f08a456d423984522b72008c229002108de1148322844308a435e41f3845225420eec2291081076e114879a835b08a43c241a784521df20c6c2290ee5061e114818c82af08a43a9413d845217a209cc2290bb904961148588824308a424c411f84520ff208dc22905d903b6114837e804708a401140eb841202261f1821c810b14840a940838846142a03bc2a10605018e26e8e8c80bf150426e84e080bb18c481c405588421be201cc62f086a2cf201ac44d193500a62cf86b6804f08fc4be401787660ec42004013804e3dcc7c68013094e12ac25a84b91efa3e1c719801700523d5c84484691931005e7c680271ee6004c25c8e33096a3e1c2558f7d056e3e4c01a8f3708d2005a01acf670026129c0138f731f1a12d47c384ab1efa00d425c8e3300d600a47ab9089028e3d148b48ee5217e1c74332918f02ad00a67c680271ee6004c25c8e33096a3e1c25581391ef9005e3388f568027009c7b98f8d0bca00e402e8e33005a017c7ab80291f0e3d9c00986eb0dda41ec84c87b70f5208843bc8ef709b63e4474b82dd0c9a1abc7ca91d11f563cdc2df869306ea093a009c02700ba004c01484d11f0e3dcc719802d00723e342e98ebf00e2005c02b8f450c2a015200bc013004e017401484d11c663d9c7b98f8d19663c242ae802d00723e1c2e98ebf01124cec0ec81e11d2e005c2a5402980ba38cc0318f7d00b200e401440638986004a02fc05f1e8a3e343388f930c2609c47c8861d00c60c6c33140639f1a004c33d8f8709863df430180271ee60174719802d007247a475f405580aa12942ae8f0880bf3e3433d8f870026017c2618f7c80bf01747198f8d004e3dcc3dc8f8d007201da02ec05d1eae3e3433d805f1f0d01767c6805d1f22069c02fc4cf002501760098083213e3cdc0318f93235a3d1402f8f8d004e3dcc01c80131f2a03ac77284c71efa017412f8ebf027603b441840639f1a021400940398072018c7c840858cde020e2678f8680c73e340418f5700c63d1414182771c66427c79b40638106018c7ab4083827a3e3201ccf8d007219dc7ab403980263e3401c8f45050638cc26781a680733e3401c90630571018e7c68f6713ce27a201ccf8d00d2046c7194013802638cc01c811b1f1900e601c80831efa009c7b980131c6600b47c687a90dda02140318f86810b021474b8f8d004e3dcc0098e33005a) (ReplayFast.packedGroup 6 0xb7c00986af1efe3e147ae86010bc61a141c086930f6a1ef43df86e10d4642fc1d183a11e5a3c0c79f909d1c6a157441f43a98a22241a170c5ab114503ee35482a90fe903862b6856501f60384170902f0b6614b435c8555002615a44808f031f0a3dfc7ae86850c021a7c3e087c90f8e41ec397877b23763cfc844855f1eea14ec24d81731ed50cc617482e700920fe207dc0e10b6603ec817852d066215a42ae890111561792198c5b3205e14b400980e1084e082406d85690aba24048f590c71dbe38ac7ba8f6b095a3e1436e8f5c81f70b8407086a9084e07dc2d9858908a2070441681c71a1615a42ae89010a5e16d43c787970fa61b9c30a88ab01f606241fc8401071a0b8c42091e724862cb441f88b281f722ac2ae8d0b038e07240e084510aaa03ec42283a90cc620fc6fd83308cc70aa466680a1064a20fc22e931311d1182e2e1860a8c2b20b430a460b8b8e17141b990c08bcb1b647ba8e2b1ed612b42d588a081c315940704529a2d620c433140e185c21ae421385b30aaa15a4070855d205e004c41785291eea182c7c28f7f0d0a1a7c3e087c720f61dec24d8f6b0db247ac104449b89564d1424d92cf1dbe01448b18e2a87532a247ba80131efe3d747b58f3f0bca1fc2070c56905c21ae42d9855501c242248178013105e14a479f8f0307521a847bf8f5d0f921cbc8dd40e18ad2210c07091eb0b6615a4294882f1e063dac7ba80130c163e147bf8f5d0d0a12ac3b848439086157a198c35d06621e8242bc5ab151d214e5448e1085c30b84425c5a9122d211647b88fb2496237a421c57f05ed21061fa8cb68c7b190c31e80ec871b00141c6483f9cde14244368ffe905b0324416483787920f3c5d9482190422f32418c373238520be28c8513184120b606d81248c4b16040594347868e189240cc40517091d0e06487428efb0dbc64d42e18b560b8229dc4270afe14ec17b845f01b6065a170c2e1069a147481785b30efa067a170c56d150216cc36885650b4649f4839929701922064170482197e2313c4068c5a85c3049410e821b021e1fec72182e12611206e1f78dd507f12066226903b043a07040ab48178d224ad2031c3c10d22018a40ac2530755204e3cf8443043a070440284431baa109c08790c3001a0644991480d878a215a3fdc0150016065a280c03d0a011fc62558c708f070f3c0b492988b8300e436485c08b2b11342ca474381b6008a163c4070a3a02f431984e70f061b9c3a182c707ba4c2a163c0bd0c660b1a3f6c5ab1505170662885c10e551fae1e7887a8efb35ac693463b8c8218ec07645c18d8200e601c86cf0b8100e648880390efa0d2c1a28ac08efb00e4488877d06962c723bec5c10efa244401c833906962b422e0c0390b8224423f1c44d0f361f140ab903a8f8b06bc10e45c1869a302a01ccc53007215e42e04777984a185c58845c18eee114c2e0477798a20dc401c8c0b0eee10bc3b38bea89031204282479b884e4bda3bbc9110816325a1d6c22307591cde35990768bab11ac1b94359883a0d6465845c18baa302c01c89110b8202ac5e886c718ce1cdc5b58cc51462083420e8c5d0d222c7487282331e691cde20d834f196216c455347358db61cda2e0c735122200e43be851d0b821ddc2d0907725de46fc0658175035a11e22e0c52d0b811df620d834f19621cd63638fe88dfb1c447ee45d58baa302a369c6d30e691756628803912221b1c0898aef0a3a20547c145cf85960b5420045c18c9a17047c0446b8b9e175423545c18c5e18c45ac456f8c661bf201ccc53136a00e43d480550ade1b145af891106821f943e283a48adf01543cd80390b821ea448886c516be1df42b7875f0e22401c513456f868215ba3bec1f9030e0d043be87c58ebe1f4c31892ec8f3700e43f187a88efb117412b879a815f074c6518159216100e648880550f52170401c86c50f8a02bc62a85b1153502be8178a27069a07e4057456f88ba095c3be40afa5c202bc21a813d17a502be970840b08b61d7c3888ea9189215bc00380ae8f8b1ea4488834d00aa1ea436287c5086a10bc5fd47c580aa00e43d4902f0816116c3af8711144e3aa42b88c488d571aac85440398f5200e402a86c512221f941a687c48fcb10d42198aaa8f8b102c22d875f0fa6333c619403980aa17042a187a90d8a24441a680390f8a10d48278c328a87165c2a14039943a00e451a45c18f5201545cc86c515de044c488833508a60d747a942bd857a170236fc2bd0dbd088e15e822280130af40044735857a1cd239bc2bd0e6d1e6615e87988db70af436d47e3922230cc6b78b5e8a830aac0ed4043884e010a02fc05f0a811f1627d8c408f7319641ecc62f0a2a0ce40ca867f07b60f6481f47a998161b3c02a47a3a3d61b6485847858846010a02ac05518a11d4e218921480ab244428e8c5312220154394c47710d21f6a02acc530ea6015439485a90f0a31523cdc3cf17a51e165af8911069a1e1420581950ca6342a3c2d02f18651df61e98b208ea71d4c605472d82ae49da02ac9b50ea6314c488872903f21b443548451228a375402a8a2718161cb43bc834d25c22f1a3bcd1412096074a02ac7530e52314c3688a27181601543968910815f412c5e340559d3e451422881f91aae02bc6a6805517322f1c2188b048ea71d4c62847778e5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3ddc5a914591ede2d483370aca1ece649816b189d19c62048f2a89d31dd43d9877b132e13a4028867111e91ece3bd8997141a303c17d85651811179606880c50bc91dee36087758b523042351c6330d450e1e4dc83870c4a040407e81390b960f8c0678125824a08721c3c4c5251e0e1c392c98d0782260a1c3c61b131a260c4d989630d220d8c21380d524b20e1a24cc6a709311c762038c6e8c37102c30d46258b3a0fcc0678ad889d3131494784511d3e45146ea80fd0382091c2e58c0f18122f644068bb4898b186426280cf01861814092821a898b186437e860f024a181431244998b4641cc94b86770932057426284e88dfb108c0c482088d470cb433f46938c5e2dca33bc693075219da349c51d0ced1a261a28b4c8ce3303c3388b888cef014419e80510b660d6c6934671980a49e45a64625a0760fbc3128ad88cdb316c5b28d6f187116962d2902880a300dc85a805089cb072427242e18fa60b822f1c0810e1514e629c8ab680a315b402842e1a4621bf2028c56900a200dc363866d0b660284480852f05c2201494792750bc519b62d488be8bef43ac0e485a586360eea29cceef2199146629c868885fb0ba41a3864685bb0bf416e828124cd0b7679782731e81048e7b58edf1e5a0b747c24051806e42d401b85690ada1b1c20d85b300a2169491180a10a3249d409145a580a200dc2b285690ada1b1c05085a50bed146676285188bef16cc298885b1d5a1462028c0370aca15a42b686c70836110c02884650b4b14742d9852f0226327c0508f831c56449c04c807d12a5014601b8569000e014436585650b6616942fb8c7f088607e410e8221016244ea2fbc805006d17be2e187b28bc73d74715827f1e7d14662d5817289e33f8424d901b0ce2408224dc66d0cee40721eac1fb0e49048e2978122832f484417341738b52292a028d02f006e01442b186c7022616cc296851d0aca15b47c1856902e6028446c809882173bac0858196868f0ba42fb82e280a340bc01b90b500a102ee13181cb0775014602880370d8e16cc28e852d0226044475b8f83068e16ac05d434781e20232070c0230e8602ca05dc5a914d1023632c8aa080a300dc20d84430f3e08746ea882d03824c8c0c8804900a20aa44194051902600de2b280bb11ea00dc28e85690b661b4482e86af07a900de2b4803701c242cc68481a704821aa422791410d720aa405d84210aaa16cc1a3852f1e5a126c3218e3f196a0b940668311004601440098f851e7e1a14306869f0f921cbc0468f5c89371ae41ba82b50aaa05cc0098f851ed61a14278871d0f7e1a7c3008f7e868f14646004061805a0182070c0e1017623d2070c5650ada15a41a385b320ba1b4407080bb053b16ac54040e1817603842d98e9f228a31fc28e852f217a0a7476f8a0b180605ac4c94347817623d42d983470aca1b44357851d0ad20f5601b83750aaa16cc29881731f0a3dac2f780131eba3dfc34286010d461a4a1a3c5690a3a16cc29880130d7202ec01b837501c20ad42aa85650b6a05cc7c28f7f0f1e3dac34286010bc61c4434f87c10f8e41ec84c87b70ef613c48b6869309363cb437b8f751c6e0d1c4ed40bb8ad21dd401b905d0ada342405d84210b661b44480852f1a6e3d7444683c911da0da4814844b0bb246a48e183d48eeb038405d803706ea15542d985650ad214c442d81730b6a3e147b580131eba3dfc3c786850c021c443e987750d471ed43dd90cf0f7e426c24d86a31eea0e8c2ae8f028eeb17bc8b68693204e4bb431788968d4310bc21888d48d2f44a485e434790223b1205dc5650d2e02ec1a3803710e21a843994771886a10bc53f47338b561b862d48aa08d43342415485ab081242cc32981a70d820904350864320620c94188845b0bb210bc53b46a18b5610245479225153d1a5e05d83470b56102401b834d10e20b7c22d8a63086a10bc28e8a6914ba1b042528a6705f624da27cc43508622e7a05dc0bb068e13e432488610f1e1c44754856d0cc716a44dd46498b52313a27cc037097e10840fc844d055216cc35486c11d3e42cc07d91410212041c1898e81004e055c81882e31d7618a405a84f90d2e14743ba8b148c2b10bc2188b7c8bcb04948a240bb817641741a3856d10c21e3c3cb87110dce409c2f2816b137233d44b945e5989a33d45cb40bb806e12fc05d9035068e0d3482785c98b5230e205dc3470b66038474f851d0a5a31fc96d91050ffa3a3c0c980bb1dbe30c40b589a8868f03841a385ab139d0d1e070803710c212fc3cb86e7140e0d1c4f042df866a172201bc569006d08f69828764806f00dc48080e1006e226447085650bca243a01bc565006e038416f403781c200dc28c8a131772308c9538c28806f16cc07082b50aaa14bc36886b90026185426d856d01463dfc7c28edf0bc61804342869f0f8241ec84c8037047a3dac8ec8f2c8c2b16cc070852f0da2004c35c82b50aaa15b40518f7f1f0a3d7476f86010d0a0e0434f87c121321edc11e916d1e5a42747b540df8912037c282429d9d3e342c8fc87fd053a3dd216fc6c10ada417416f4035855200d214ecf7f0a7612cc14e8e2a8bcb1924855453b9eea3dfc25584b31ed6010471543a1874214ec25587328a773ddc25c8e2887433da47b684b31c4d0b7e05185b30aaa216c2988edf0da2) (ReplayFast.packedGroup 6 0x70c1ca824500460e4c157838c838f018c0e38051075216ac547928f0b5230e43608688838f00dc03183a90a22113408290eb0432071c3238a0507920cac16389ed04be1d7c3e985a908ee288c3608a208c8f00dc288810521d60ea403185a90c8e1b045f483c9085e0e7c2b28c3e8c8f041487586470d13065c2178be28c8f11340828219038e43ac195c351065514460318856875305cc0318c0486570aa466642c7880e10244f6425f9e562d041a1845c82e7018c2d48172826704cc2da40e986a2217408f842920da278a031c3a90c8e0cac32383a90a22018c163888c80c7144432385b30a5a01441d4825f111a265c05e8063137212f407445118c8e01441d48962887f18cc1a18510875310fc32383a8887f10fc12f86c10d8e191c3448741251e0b1c476854b12291d06360805111924a3c5b18b43085e128a344c051169a23d405e8063181d11ee1a192fe887f10fc32385a90d12212c163c341058d10fe32383a9087e0ed63658774862b11ec18a83b4887f191c02885b30c9a10fc29686331f0110fe32380510c9a16cc296843e8c8f097c90c80368abb184c10c81c1038e10a483682428a270f243ce4511880e4bfc1ee855c84bf16ac49f851104be01442d985ab0c8e144c360852d0c9a0ab47c0443f887e3e02323c25f0752144412f80510b661b0429686468a2314442d5825f00a216a452d88a9017a0d1403182c715621b2c5434721886a4c2a323c64d118e3e0221fc62f16c50e1622390f685a3109c06a835120be191c21382a901aa0d1a12fc25f087d064622381f7084e0aa406a8351027a1c841688209000a012408183d50321097e2d5825f0f1e1e5c3e986e70e8233fc1c38a9f24561b0451d930b086a292a117c385045d1dc60c5817b0eb703fc081802285a3111c0fb8427055203541a882d110b91ce63a78c0884bf097c2d586e10d821ce212fc25f087f14442da425f8b561e3c3e9825f0d8210fa12fc5ab0e82097c30889cf0f2e1b9c3c7871108123aa422c83c90aca29e212fc5ab006e0d44376819f0d4e011412f47418b561bb45404739939e2a7c4288a508ddb1b1c399425f8f1e1c4412f46a38b5616a44ea4693823e0d1a273c51109ce1d0492844e78eb6139a344c05116c915764eb80bf0e7114ee20e80d50e4248cc991432b8a262232097c41b06aa488a01bc5a9025e00dc0b9c6c7187104be2888689025e0cac0b980bd00c62e720b9c12f02e600dc36382b8865704bc0b98051165d04be0b98689006e16a42ae812f0d8e014432685b30d264b9c7c0412f817a0cac2d5812f01de201429d455d8b52014436386ed124242ec468453ba4f22a7a0b9c56902e510fe4e78491153d097e53689cf16ae24fa0b9c0370d8e1a242d985b50f1e10fc2d5825f0b5214ec2628acb19a229fc4a28a8d154a11d47ac83cb02e514ee20c87d30d8e14ec3bf8805043a149c08984650aca04ec2ae8f831d320e8404c453b8fa6110c3bf425f8b5610fc2da878f0fa600dc36386890b5214ec3d4825f0d4514ee36385b30ee2110c402821d0382149c2b2855d0c0a14ec49c47718ee22512351c821137510fe01b8689251e10fc2da878f0e221b1c2d985ab0f6e1d440e581c323c60d5432686a31596091c293805e8f6f16d43c787d30b521ea655892af14e918ee20b863a8eff27542488ab08d4716a4351463b88222732156c62f0c662962074c0e91d1d090e08f863b05d20b9c15683f9048603b23b8c9d50bda29d2351ca5b13ae2752344c6cb006d19de467889b017e2342070c3f901c10cbe1e3832e8ce30d34344449b8cf2126a336c51d12010ea628e83a8871b0e3c1c64077865a01da30ac6af0f5111ee21f847a86471124191461188661dc2305c0510b8104d6032813484e3111c13845eb880e323a2f2c409101507b60f68b8e8b9b104c5df452983b217aa022c4210089061e0fb818689d310c42198a5e863f10c421a843314d100de01b8569063d13961e4867089bb4c2c59743878692330a01bc0370e6616ac01b8a8f006e29841c380370d82126619b843109422a7a1c3c03705390ae62d488dc80c742ec31b877e806f018c2e480631726018c24c84e9086200dc0cbcb55242a30da01bc45100c612640fc80370bca26a40cb8427260213148a282091a164a3c0e08d5f0572428c01e852900921844596856907422bea0cbca1b186e0bec2b28c3080c7126427484dd00c6065c3de83870b5219b448b43878aca0e1a0cbc06309d2126426e819712e62cbc5ce8d6f2176236c3ee84c50dce4a3c30a84e4832f018c274849909ba065c2e68677086213142da878f0f2e1f4c37390bb10aa2cda2e6cb630f7e1d8c68586e30ca61a8a0cbc43112c626e41948c7680c713a424c84dd006e4c04262928f032e40d41c38063047a139642a8b750d4a2dea031c97912ea25b4031896e870f4a3c26283870b5220820cbc037104e160c21380d504124a3c26281f908a2451474f82b91a160704024804b0c1614a40cb85cd027e191c02f44dd89ba1ef433187bb08622c1427285a9179a12fc3db8bf089cb16a462d42e188420b8226ec4dd173a27e44b982fb172e139430a8b7d0f6f0f2431781b289bb342c32987b709ba28aa3dbc409047a10c419b845a893312643db47bf88620ca41d247b78d8213a427c87b70f7b16a45cf47b78cc6)) (q (ReplayFast.packedGroup 6 0x7fe36092fd26161d7c3a4873b03fe114c26d80bf153a16bc1d48bd0877f10fc51443ab880e21b21d4ca3116d618cc1178b1c874f45741df438587da0c0e1fa836d0b7505de0bb81f484e308cc523424186a20aa465c41b5881606161e0923e817f30d40c286b9017e1b42075c351055209c2070c6050c1e06d407040e984663e8205fcc0d030a128c05f80eb0d7203a4100c5b1153903ae05f80eb0b622c4c1e682011bea0cac5e442018ada16b455340eb90e248ac21a85b1162628a420484570eba2a743b38bed17361d343a2865904a60e9c18083df01de0eac0ce821a817f10d4075856f0b62090495080bf08ae37d4353887f14ae291c31988ff18f20e1453840bfa54215bc3af80bf08de48d205fc73b0e22295c52389d10c6602fc1d482c504024b0c53842418ade41cc93e928102ea199405a81650482096c1818585036a31ea2c2ca57148e4bec5384385884a0da41c2883b0e8e37822b7c34906862b0a181cb470ade2004181456f968e2bb45d786330751090693e817503761992075c35710e21ae42d880eb253a0902075d073016a2e6c2b78a5701d648d223dc40910c911c62b28aa6854b295c23d89d084832cc423889fa830b0614606422d88520aa4172905f089e1aa48a08241045a188c2c28e42830b128c8f781850d260a9243cc3cd0dfd1a4e3178c5687030a7c17f91a0854b0a9462c427190fe09c2152c2a504c22a7462b838108662cf2152c69310e20a9420588791aca37d491f487d948e0f1c53d42a590e22e9c5918aad08623a7c8a2876701de06741528bfd065e1d7443e4693886621c4349487da1aa23fc2048bd50dae28da43cc767153906168f781850da10a965fe83c7164506168f7818504c20a9243bc36917b91a4e59e8c56830b47bc971864d06ae21c47a840e998f6113408281af036a03a20bbc177030a008a0d3c44f06a20aa427983b9034e0f941b7869287030d2458942a5953a10cc62b921516c1088e20b836302ce1a2c1c0868f07c20eac152822290e747d45eb487186920cdc5694227969e02fc5074225844a089c3aa447188e210fc5c5486d90da4942437c337065a257a436c8010e3921ae4dd898d0d3626d2434cc872299219685583cd2301217e21883c106c62c2438e44a3894626da42ec1131d79216e1a1834d1111128e36484a290af4794175477d8552111c3be4853924e26640b8897e902b10f440a44a3936e1b3c4db86c510a6215c4e389a1136227242058ccf0fba1b9c34c897b094610cc4a292190a86224c6b7896a8947128c90a8893247225aa42bc9b9132e21744cb8853135210d43179215167a0cdc42b9219086a48542d88941247224d242bc97724722572429c9bb10a6215c2d88943251e16b44e1485790ae217442d899490bb217c4d4485790ae16c449d928f0b5a266a42bc8570b6224f494785ad1355215e21a862f167a0cdc42b85b1127d214e4d4885310ba26844c889c9085e128c3178893167a486419b897a90bb2174432899f112224bc21a84fe90cb216c42fc62f086a128c59e8349110d21764dc88530c5e21744939219086a2cf419b892490bb265c24887dd0dce1a6442bd21912e5214e42b885290b7222c27d892690af215c49d8945128618bc21a8b3d069224ca42bc5b11375214e4d885b11279212e2d380548fe31aa422887f1228a375474f8d4d107a235c1598d0a908b45142f48e9f037e091c421c6fd0c09210688f83a8906f342c2ec861306d207e422586a9264117263ce85c8832f04e40cb8c7a906700dc3ce85a71865205632c858a8e3f108438f47a7879e101422a472b86c61caa09cc5e9225e03f409c85cb02420f94067824703b648ea2a0c42103f211241b49245190e0e4c2a0838c8f3b00dc16387a70f3a20c42d385890b82486440a4831806e20be2d383708feb04dc83947f1884e03543f8479d858e1b043ce80370b4e1fd23cec2c70d821e722dfc45103f21aa4154914106a2041482584ed0b7e0c723cec7a7058e00dc2d3879c904310c442a479d8d5200e41b881f908a220541548351020a13b418e80730ef2314c3ce906919fd20566298b99102710c4374480b88a2425c74f47f596be314c4288a268fe3451474f883d02360822395c4370e551fb61658aea8f8f169c3f647c188961d448528e030c261afa3dbc5a718151ea6354842119aa0aac225823f03b6342c42984ec8f4f0b1c01b85a70d8e302a3ceca2716ae2f1a3b5c8370ed611747958341169518863bf8fcf2049168e2d186a7084618823bfcb4b0f7e2e0a3b5c407080a2cfa138c44d04e10fe61fc8cd486570da422481f919360aac210832a8e83114c0cf46218c42390a2a0c5410f4d188666a8621211a37aa395c3cb10291a262d385c08c8f169c30545118d9624821ffc03700c508be206833f07a208cc1d482c3016a0f7c11743a9867e2b9a195cc8703b61d42163c5a7006e1caa138c1051aba31ea0cbd297221249f2031c5a718a900de03180371351011609e83ff008900de03183a904e2014401b86c1058e0cac2178196865723ac5a0872917cd0b1e031928f10ad00de13883a900c600dc2d4890d17d2071e1e4887a806f09c402881c7006e0b1c12290732436159497442c782e6067a138c063006e486442b425f8a2e16d2122c44703ee108c13883691a12456c05d876b01da) (ReplayFast.packedGroup 6 0x9266d4875e80ef092403b835516c109261408019056a1934971841306a609241418bd517822de45eb8415102a42ea141c019056a4b8c32682331f520f44251828b0ada0a92124c24922264934141441380321b42141cec32416408c73e82831f910f5600c8c56873f39b473c84ab1cc90cae09f8e9e851b04ec74f42818d8e01da05fc0bf051a0a0414b8e44851b3f1413f8e7685170cac1cf828b051a39da1cfce5b051e3fea195cfa91f620a5c71d42a58276051c07c40bf9ff6396c1418fc080ef0c9405f822900ee2f22138c27114ad08a65e483cf181907fe30086850afe320a03bc01900ee30d2006c00d0016483a0f9ca5704e229c20cdc00d1045024604a8091004501de606845d0ebe1f4c9578c56806b0564879401980ee417403b84290d4e00d40cd81f903e60aa41a88019020a113424189e3063a4504068811f00e611e20f9c6cb03e601dc01a819b0656090c36082290a7e1594152841303b2220c1ba86af07aa07fc1cf85ad1639104e5ff85ad17f10f567eb8fb50b7a41fc13482671a1a01cc3da8fcd0bfa3f647e88e471e22433c2ab84b3259d0a9603b803504521ebc16c839700ee066c91580350656090c0f981d911061b04114856502ca0a943608077245607cc60690250ebe1c4491a902714710e7e0ff82530b5a2e92152cbdb141220e45ff42298d8207cc0ec8077006a066c1958883048648ac21482a5045238841cf825307aa10fc23891e5092a190417283ef082511c603b803503360cac12181f303b2220c91586c1054a38841cf822904a60f5421f84711f6a41fc1338d0d00e6125c7eb8fcb1e223bb47e687951fb111c60c980151d9910fe0058ecc87ab07cc03b819b2456076401a832b0d8210a41ea843f08e20b5c271803503361f9c1f6836b0a65138e8f281d911060a941148e21073e094c0b28193002a099c7e08fbd1d4a138c60384e9143d11c623890bd072d11c610e83ef05d604dc10d443f806a0f5403b842901a208fc6f582ea87ab01dc01a82d9072e01dc16c82cd03e6066c91581d9006a0cac44182a50d8238841cf84290d4e4c240ec83d50326002c01e826716590e7e1cf8af688270b9c70f80d1082510ae09b8e9e873f27941cf8b18882742f410e42a5971627ec5d18d65073d08a65ed8d650451066e365819b03e6076444184130d8207cc21581f3054a3034238845d0ebe16c4388843f147111c62d88349164910fe7548c6288572abc21585ad08e10a962b282a4845328241cf8bf4833700d403b82290ab2066a114c6a706a208a48258103057d066e03b8035048610a41b483932352321c36081f30826066c82b8fac8337066c7a3424390e210fa0cdc42905b20b5c0cd8f611d1612547ac84e30486287a274c39f1072318a21fcb8b06662bda215ca8513a22a8c97e839e8487301c274842a806b1b2c01a403f907a448a01ac0770a260aa41a880350d82307401f8ed10032113418e85ad0aba305a01fc1051da100d628981f308261b0401f922d04860f2401a8bd714060e7c5e7856519b900d60f9841300ee144c360803f06a20aa40ec843f03f20064082844d006a0c742ae861d18f510fe916856f0b6210fa121d22d0b4500fe03b8351055210a41148447020a03fc08182bf0efa1aac08f802304860b8c01f8265156e4ab22d1cbaf160a28222c2ce0d10ad15fe3ab869e8adf2c144e84513981a15bc0f98413086a144c5e48337086a14ac514456f8ade1b0460e456f8d8207cc03b8bd7175210c419b922b0a5628e2289c9fb160a2de221fcb05147110ae1cf8c3c83e701dc82e86cb017d058e0d6857f043a086c1f681010c0a07cc0b14413a45601da079c0f501e61cd219dc33b06522b4a1d4c23907510efe314802885a7104c9394203865a4992074c33f01d108065cd8253162507fe5d48bff04a62c920cbc4490d7901de3658c0d16c207fc90c807704024a843608d6506864c2c3ae8b9b05a6316203bc197186a167c5c88201254201dc514834317920f3c22e8bc902d2080a1bec59f17210b4e1be8bec80ef0b4c03b9219153901de36082d308a602fc2cf834304024a8454e83bf245a10ac28983a50eba1d1403b922d06860e943ae843f0b0a48b41a183a50ebe1cec3888e430c5216b45d482a1223208c48cf83968a2715bc3ae87450a2601de9458b9b01de01dc62c4513a54215bc3ae83430a2616166338ba506fa2fe2289c5130b5a2ea442f8bfe8adf48b498545138b5a2f5a21fca390b5a28c2215c34312ee271c4c7837d0eba1efa1dfc767138e25042d691d68757471c88c43a98a0a141c24484d500450b4e3608806854b16c4913422f8b5e3142100c42b0a1630d40cbcb6108a6136c05f840706861b040cb922d04020a94117843f14120f2422b875d06fa48644fd42a5a45a08bc2d882a4845f48b451c851317fd08060cb863308a6136c05f81ff243241cc05a8bed17360f241d541ff8d8208044038aae832f0efc1a1863308a6136c05f81d90d4e10ac0ff84490272168c0cb92e924fa41cc0df83d504320b4c3fa8f5083ff07fc36092fd08560d0c319930b0ebe1cec1178369048a0e4c118911905422e6a117c6c125fa4c2c3af87490e7618cc22984db017e2c4c1178bc883ff1b0497e842b03ee0d0c31984070d4e4c2c3af873b03fe0da48ff8393088e08c488c82a11df1))) (q (q (ReplayFast.packedGroup 6 0x10644dc846512a60d54086896284bf07fc0dc85a91822110c20c8c5b08ca0d545b284770fb61c5c38382058b4e08120ffc2c70b52245c19c825f18b6167c82e8b65054207fc2e6425f922e33143238b648267147409941b984be2ddc12f81b908521ff423340e18b1a209c3cd81750b0203820dcc25f037220cc4c141b988521b0421f825f037210c45e58a01205e0efa0dcc25f130610fc214825f0372280481780d70fe64a3c3258dfb009601246858229263e0cac15d8867156910fe12f843f08cf169c5e3443f84be260c12f84310aca0cdc649816b178910a612f83ff8b522f3214dc1012219097e12f829b07160b7a1d5c5c912e50e2e2b680368537097c14d856d05bd0a6e0dc825f0536020c4fc429b84be0a6c16fc5a717310a6e12f87bd08ce159414d8711204e1fdc4b9429b8ebe25cc2728b7c84bf06e416f86c104be3a7c8a280fd035a44e48a28e9f01fa06b404987671bf61ff42298357156e256a12fc25f053620cc2188337094226a214dc833006e169c4e1425f87160eac14d825f205e0f762d38a2684bf0a6c81786990eca1e042b4825f14250a6e41b83dd070210c419b869919261d8c0b587310b4e312419b857316222fac3bb8c2507a6094c040829a87bb0f7434c87650f0215a412f89a287bb159421883370d32324c3b2816b0f0215a412f8c22875740bc51583ab0aca26e42188337192605ac626438b871600dc1ff883307ba24aa1ffc8450fe10f76229886f0862102422d875f0fa60f7467f921512c10f764d7862712d10e2e041838b07ba10c41df85a714650f761c58431098a28ac262921513dd0e2e218838b07560efe2d3921516bd0eae2d38c52871710c42b2838b073a0eac90a8962875710c40b5833719250e7690a8b5c847314840808605047212021c5c565097e10c45f78c4d09ee26e21c0c5a713690dde0df8e3885bf06e43a082df0b5241741ff856d00c50b7e16f92810b5228b42d4856d06ee0e042d38b6c8703189c2d38c4086ef1094218802916ca18a419482a10f7e324c3af81650e760eaa16fc5a905be0ddc41989b112d624c4203863320e602d4273437785be49fc51642df88622d944dd83290f66169c2b28c5485870aac8ce4163a08a49b406780c302c5081662a8565189d071e20389ee816345140d78e9f0ffa1aa40fc85a10aea1c9c058859108d614f20dcc6470372071c229833d040a236c161928105be16a4360889a85bf109421884091926116c0b2875f072e1c4439d82310b523e6436088d10cee0a8448683bf223108160dc81c705be2ddc94086c113f216a459984f904090b7e21883770b520e0416f8bcc870308143608b3e86ef0ddc36092810f750dde21882050b521b045b242df8b1228020dcc647038e06e45bb8431054b2f2c90a8b368373191c229835b067a1d041bb82df0cce06e446086a1242906e63a0845306b60cf4152837705be147419784a50372342c1ce865316561ec44fb437788a60d6c19e874108620ddc90a832f094a06e41ce8b4286ef114c1ad833d0e820b7e16f832f8b4e00e216fc4a503720e745f742a59d3e3aac50b926c83ff18a472141c783fe071c360866283ff071c0ff897912da0a94323895c854b16a44bd9215085e169c4b784670b8107fe32389630f7e1d7c3e984771371071e0ff88db03fe071c15282c38b521b0447242a58d121b0419b84bf0b5223c48128765260a145c2b4890483ff071c419905d03fe071c5bb834d0a3a20cc2cf86a703f210943608e430c5216d43c787970e761b9c1528b330c42101c3e742a5886a13720ffc1c7106641740e384310a3a1b042d485b50f2e1b9c9858b64838f0a940e381ff11a60b0c32388c0858716cc90a86a1097e212a0ffc431242a169c30588c8838f191c0ff82a50e5216cc594884b097e071c59541ff869a0a9428e85a90e52114c2188699256a169c3b187650c161b8c3c0835b18fa2d9468586530d022cdc2e08451097e37ec6ea80130a7207fa152cbcb122a2e743a082a5106e21ec1e48bee854b1d04218834d0a3a07e415284230b6a1e343cb87450dce4c2c8128b490df240a43298380854b147408e823d05bd0a2e219847a80ef492c3488171071500be5e48b130032315c192802f06aa01dc92a8353173628a45b08255881e0a8483382330c62487a114d0e90b8641c20d8c44b01bf06c4917402f981a2f241ea8077005e08a481780df079a0f3c12d876712ad037e017822906a20c9422e875f0e220a2c06f843104a90a2e5ab8a2881bf00bc11480190da20c9422e875f0fa6492c3ae807706a24514195819d136e1d9c0d78e9f0c0a03bc14581b30c52037c58c8ba3065e2fd2145c9fb13ca0cbc50442559aca1d9c4bb4229805e006411482610da108a65cd875316c1080e1508631054a0ddc12a8202805f08a41a88dc7005e08a2138c5a1104d00be1928077205e101422d875f0fa61c443ae8745056a136c08b8847145220748d388590dee18ac316868b005e059c1bd8755014e030437880090f321b5412c8657060203d454e4229864a08a420283dd0866295c5238271135a18c4401422980ee1014192845b0ebe1f4c925842904520f34161828b163110a632f8b6086f3153c31242c393ca4a7c22d42a5a4c20de4141428b8d76255a141d2bd05850a0628290a7090e134a03bc0771625) (ReplayFast.packedGroup 6 0x3ec17d410986ea0dc401b883302ae063c07dc6a9089e4504210835101b204241fd80fa831f191c01b410988420aa41a880d901fe129417483470212008a0abc833006e41741ba83710ac6067a01bc157006e20c20bec5d90da1055e2d58037127e00dc0be815704f220bc01b837506e2091452884770fba1b9c54086a514ed055e0be8157031e495401b86c708e105f60ab828702fa00dc49f89b912c61ffc4cb4287806e20bc2d5803704f215944e78a5108ee1f6c54c8717050d09e60ab818f806e2a7a0bec6c702f9061e2d5893e82fb16ac01b8fe90b5200dc0ab8ab10906120209ec5ab0279055e2d586c1027b00dc37040ff855e03fc26a80c7016504260818302806f05f41ba8371030e055c01b83510c8d00de01b85b3021204142df81f9027a0aa42b1837d0da104260fc813d031e042408382790e46269a13cc421055243f49608278831f07e409e836c82af0dd41b8817d03f204f42108187089a063c164832f1f72055a197c5b31d3e0fd2164c37506e205f40c3844d03f204f40c7827988420aa422681f906da041c0848157073238e4002926a831f1664244818f0ede20f410e417d86ea0dc490c817c80c716a403141e5a4a61b420bec2c902fa00dc197417d82fa0d7c1ba8371030e16cc1da84191f72055c402417d87020b240c3837506e216cc1da817d06ee09e20bec5b3030e0ed42cc837506e210941f381e502ae14dc0be849e884b0dd41b881870b660ed41648fb904f309e436843b58912063c66c85730a5e46c21c0c37509920dc2164c6cb06be0c540c3859b06ea0dc45c88565059210942f987af089a0dac181810903a608721bec44d063a07e435384250802187410c436d855207920c3c187062b20cc17dc03707010a56848917485230a4414a8f5e83cb11346ae8218830f07e41ba83710b66061c09e8369219606340f2837d0da23a7c2ec831b205107961b4844d03f210644048c87072642f400283150431061e1ba837103ca061c360837506e21aa413091450ed20db474f80ef0d8e130c1af83b505f50db622681f900a21de20f2c37506e248641ba83710b660db40f283f5a0ba0d3c36841e586ea0dc422681e5040e0fd410c84790212134a1fac0a10ad24bd20f2c36d0d120dd41b8835f0d96079440280ef061e3b1417dc2fb097d0db62d9837506e23efc368844d0b3e390c82e8425238218fc181836b02ae33641fa86a70c720db4076909108520872269ceef109d10a60fc85b3107a15a42ad80a10a5e19b426081291e9a20fc46242fba1be278417d8429157912fe25f892289931064226846489870c6c68542fb917a22e417d8894897f221c2148946894b0d4415484212581119e03a84668943147448b41e5889a18640f2815724ee1ada24fc8f3072d125630f880888f726fc90a896486e3169c030c05500c20dc21c5c73f05a501862d5856d00c2015423d86c7006e1b2c1c592550b52120e01b894513aa120c2b28aa489071c1c0b582fb0e261c6428687890fba151423b881d08e6296c314908a88f71b2c363847b0715120645489d5198a296a23dc05108e316a452d85a90e5222a21c5c5a915610c9e150832724b50186030805506e101860dc805508e201841c543ab918e4b5a030c5ab0ada11ec26d83370862159403083ab1532273c649816b127d0eae1d58421066e10c410881650902143454f8a990d322cf43af86290f0e4aac98f4481953e08f434c43ab88622a7c90a8a5080c30cdc2d9805106b615a403083aa88f71b04370447180aa0a72235c0d905cd0ffe1998af4877f147445143ab8cda3d32042c09701090ae62b685c0837301542d58a6080c304442978eb3094e133c26184c91c463d2c7a78f4900a6180c03040558372015415c856d17121b1c5cc83598b5a2e7a15cc1b900aa0ae45bb835907fe1b1c1d54359971225cc221841908ca0d5459780830d9627e41ac8287172e159416f43598e321f7423b8b9c85730efc02a847107560ae41ac86cb0c8e11ac430878f0e22401c597446b88d627f21acd02f06b111c636383be88d71ca44f543ff92e21e745c343bf80aa06e45c44055877e01541ff417b8272153c0bd821920fa052a21fc41b0ece45140d784510d5207e440585d50801096612c830082b707e43cd84270f8a1d9c663881b04121004685916b02b50efe363805503722ed20ffc6c7176901560dc8055077e07fc363843e88cf46ac685443f887e451474f80fd227206b221fd1451d3e03f40d680930cce37ec1ab8ab715e910a628e8606877f01540dc81ff0d8e265c36387b70d8e1b0426285650ad20efc3c785b50a2e30021dfca0d0e22303c3838c0883ff07fc3638054876b2adc8668d191ddd07fe02a81b90d821a2402888f5181e1ca45a64055837201540ff82c78b521e7c0314177888640cc8de80fd020204ec0bb41ff8ada306202ac1b903fe01541638a2d076a0b1c22184190d9611941aa843d145627bc4f086590c6210542c58476858f0ed492a82c6876b265c2e48083141901560ff81b9076a1b2c02a43b5876a16a44d043b580aa16a4508883311fa167c212905d1c860d6c19e851d1a2901562d48c11076a16a420c85b31262169c02a43b58b5210641da883280ab01540b9c25f02e50ed6516825f8b4246fc24f820e83ff06e41da81ff0372097c4dd89970886)) (q (ReplayFast.packedGroup 6 0x3ac4c140e18b5629b2030c13d01c2055c03092e116ae1c643ee881d0cf217b20abc061027a2d5c388875f01c20e1c3608b1481c301842d386c70852038439c413d82b6018409e874f144a15941ee40cd819a13b406c829b037e076c1d4848906560c3402482e680c301840ab8261030d01860ce8061030e322474f80ef0482181c2d3860b12c5055e03085a702ae0674953837d1365055e122818708a207e40ad83750d8e1aa48a28e9f04721abc2d385c10c16342c94781c1085a055a120c061111908e60ce86c700c21b0432383f4833b018411c413d8d82056c51540618d8e018409e4187833a03ac0c3423982b624aa0cec5a70c1608e2054c0cd015211f20adc15b033e09040ce829d0e9e0ed42e99219205e2e5c218839c876b0ed42b2882e876b067414e874f075b16ac54c429d833a1abc0ad819f01d60904363829d0ba6486481783ad086221bc40b847a86fb15944da429d82b6067c2d08827047316ac1be419d82b6067c0ce86c10ba615941fd419d84820efc1e7815b033e03ac1ba829d0b1245143f98651221200f4024804b033a314c3f9914502b211446ea8e9f205e48642c48d0b194208a411c919507ae2cb4581419d833e1fcc0b2914502b206742288dd5205e48642c480eb0aaa074c0f390290e1a08a43c8931f0a1a16d214ec29d07690efe0ad80eb13720a7616f815b848210943f5829d02b6191c120885b084a0efc685865312c6147402e4425877e191c14e815b048222341e784250b4e11ba212c65f08490efe12083bf053a162448a43bf8fd60a740ad858913710a76120864704f20a742d5843706fa0efc1e78874886f2214330889c853b090421b86c10c8e09e414e85af08df15942e044378d12014412086c1076a16ac1be874f079e197c529442584f222243a788ca853b250c3f588a6848310942b286c7053a10dc39c8240886f1b1c60782df0539109614e819f01d616cc21284510b12174c90c91451d3e375481787f302b2074c8148229047215f2214c6c108510a763448565053a1b1c0ad8c09086e1d3c4cb44378d8e162460744298d8e303a0adc45106ea1aa413c87e302b5109636387c6853b1b1c14e43fb953e16bc62943f5933e22444b4902b12f1088e21b8222876b16ac54f43ad84f225ca1c2d255033d0df613c893e830716740c1420ba24a483410543478ebe1c445ab8a2c862b4254903807104310bee322908a848b1b04122417b8a160f8c3f980d702f50b7e93f819e848b03ac4dc424181d6265a116c037130506be224883c833f03ac18a411f8fa64aba075c06104f20d5420d8cb10dd903862b28c0a80c316ac0308a8100c21dec0cf87fd0f6d018e32c8c1080c309e40308351035e09e41a380e106a20c942ba80630ffa0b7c2188c930b4e05c4624406184f20184075824480c3018c08f80e10d82169c0308a9f0aea29b49538a98835f03842d3882f00c229845368431066e324c0b885651531047e13c83471d3e45143fe87670d8203f408081af035a047c116857518120bec070422d8126054c2868279068e03842ba82df086216d43c78797045a1c4437390ab10322fda116c40f0f1e33bc3cb41b98cb22e22070c0e104f206e41aa86d708da0fbc1be41b984f2038420d835519621b1c35140e184f20eb4070829d0b560eb413c80d5084e08240b2902f210a48ac12086d701c206e4116849904f242141c241b9837229cc4098a6a875b16ac3dd89cf0ffa0f721c2ca630a8e299a116ca970a8e2a420c2c62f030900063548351089e0dcc8a0822d0eb618a43208385000241221d4c599075101de2078076870347ac2c24191848206421bec3550a750cbe202832e864f10dc1934173883a05ca1bbc0050b9d0dce06884a484bf107412f422f8b5608ba1b8c1b916f104260ec810885870dd41b8406186ea0182066c0cd05850db60ec85c886b310dc1d6434781d6015213ac63104e90cbe2179256865318c462343198d22492c86e8548860729d45528879149502360468a6085f74a9c60742e98b623042143c3cd104909e613c8244804706ec22380df004509e62ba80630ffa1a2413c828700c602c48a281af08a237543b38e9f0ffa162490c8605048e01540bf93230b4e304c5b38ba11876317c5f983c10c3509e603182870d8e0ba402a87670ffa16242d38b991816314c5af827917d50ba603187fd04c21a22058c5e701620b2697782c9035e1cb40d642c9889a0872031c56d00c50b1e90c8358856710bc5d642878ada1a2416382870566114c1644287858e098402a87fd050e4a9c2d382e90d96314a174c26100aa42ac388875f0ece1ff42d382fb18150a1e16382b30d963a7c077826100aa1d9c14389f885670b1c74f9145035e11443b382610d5207e401b8d0b056645ac1b984010d8210b2163c64905d21eec163805521561c443af80630eea4a3c02a88190b521dfa17dc81916fe1efc5a242e988de018a164c6c718110ac601b8bc6855f1b2c62d426589e60eec1dc8a8904ca0f94158922101d90a1e4f78a2b24961f443a28a07086e0c9c4f0427986524bc20abd16b0631039607291fe80bb105402e403786ea0dc40ab8037048b15b441741d783024c8c7558829243621dc04ec1d7007615ec04e4157a432055a0c7c1f12289055e01b813d8ada1a2201bc03706ea0dc40c78109027a) (q (ReplayFast.packedGroup 6 0x33cc1cb41b3806e3b020cac597195d03d62878194814f0abc02840098816393c7db85e503661d743af868b0d1e18ac3178745044a1c4437b816702de0dec3aa80a701821bc400486d50f3203d419b865704b10abe2bc825b054b08bc09e425b806e15e400c8c57006e0a742bc8bc9006e098474f80ef0ece00bc01b8d650aea21c412d86ff059e3b2a14ec0370af2104a11cc03704722daa099c03702662a9a143c03714510a1601b8b1284cb00dc1ea424184061c020cec09d0b824a2c0ce928883b704f40ed8215806e315c87a8bc883e700dc59d8b6f0dfe2da20ebc0371b1506ee01b81f2830300dc5a7906f11f1042601b8c26816348dc76440ab857202760588023013a11042b18b530162008c04e856303ad027601180b1015602742268b52813b02ac011926d1d56486c414887703020272055c03700464a0c055803700464a0c47c887711de06ec0c082151212102c45d83c7021106ee01b81bb00464a0c62b41bba502008a0d8c42f030b1a443f44183918e0a1445b40238af200dc5e480230162060c20e8441041a06c487281bb0d8e11b41928185048209942d09077237e02d40b2824504f218c439e4279806e2fd492586311081099601b83250d5e193497182450466464c7d483c317c9091601b92a8848300dc11cc5ad16e106ee01b81830d8e1b2c6cf41b1816242d40c140238162060c20e90b521ca06c43b381bb0472008c01b82330d5e36e411ec64d1e6108e601b85af148d06ee01b90b516c106c60c1820d0162107485a87f9064a061487286cb0362008e83b92ef0196008a0d8c03716de2c8c1198c430a2a3cb42bd8530830b00dc20e891911762334119840d0d962474348924b0c620a0c3eb87d907be1d2c39f838924c60b120c1c18300a208e40d88037016206141648d870b5e0d3453d83c10dfe15d45514185806e02c40c287e3037630d401b92d9048106ee01b86af25c610445a3834d078210bc91f4185806e10446c385af14f62a541a681848363060c0288239006e23bc21783c108220424484902f119a0d0c37f85751231042601b842f016218bc91f8343119a1f8c08441838162014411c86af03061b4481785af036206ec3598767236a483411e4183806e02c43b3805104721abc03086d1036206ec0c192e3027a4bb40edc0370fba1b9c4408b60830700dc213874303062a74208843320a200dc0ed875e84830d0431b80bd0bd642ea11ec03714ae0d7c1438a46847316b407586c100a902c62bc8037016208140558060845b00dc0554205806e2f220ffc21b043a06761f18d76816315e401b80b11735053601b8c4a819b00dc5b040b1829a1abc066819d08a61b4421880b10ece3a7c07781ff066a067c978832f0eba1d14685865322360f6401b8c3d210a2d6a0ffc0370862104448488ef066e06120cec1c90339076e3e990f4839300dc3638c0c833f00dc5f6414d829a1b2436285ad18b505360a6819d8b5a01520a6c037019a162462b413d806e2a72066c5750b5e298409e814d019a16bc0ce86c5063e0dd419a85ad06050536066813d0b5e0674362814c833b00dc6e38aa314ca2294348833525e61c0a0adc03701e22e6a09ec13d0d9e056c09e81878d8a16b4543415b827a1b3c09e86c505d105362d688a8827b00dc2d78a850d8e04ce2d68aae821316bc45240eb806e315a066c5ad019a03ac3628c5a81d700dc2d78aac81c300dc5cd40cd8d9216b401b85af0d822aba030c0371225015601b8c5880a3303401bc0370b5201845e6805100aa018490c873280a316a4028806101d6191c06684a10bd903360308893026625aa028c0cd0b520144070810902b5014609e845300c216cc368806101c20db493f86890aca04f422980610b661b4416f85a9027a038403080510fd6246c3a7892080a31a24070813d079e16ac0cf805500a21014030836d029a061c11e92a30339067e030887b1151067608480610ed623c20c3c0610941055e1e88f26829b43ac0e484470b42099209ec5a9029a0e140ab80e10e9e07642d38615027a15941d6415782ae053428e806101c20db4365902f20ee2dcc05a8469164d055e0c380e100c20db41c280d720e6307a070c5a902ad01562d480e10b5201520bdc1b7077505ce1bc817a827b1e7c0b94055827a01540ab819d0e9e0184102419d833e06740ab813d00aa018428e85b50f2e1b9c4108c10833b06740cfc061055d06760308157027a01540ce814d068e20820cec06102ae0db40ce806111fa04f402a815710421d943c08061094216d20ced27f18b5055e0ab80eb84f203ac323418780c2144447e415b80c22f320abc061137505360308c10827b16a42d58061154103fe388840f1fb6211c36f40e180c22e7a066ca2d00c300dc030409186a20414276921d193a14d431e80cc80c31b040ad80610122038415982a481c3055c030818701c2041487585a7056102460c3819f02ae03fc030815b089e03641a882a9033a0414276813d0a1a145c0a68bb9012206fc6ae413d80c2113c08284ed027a0aa41a8831d00e633340828321047a0e1a0cec06101c1061e36080610c8e09e40c3819d045a169c2e088e103b61ca459b41db82ae42cc360815b00c221ec1e485f71761067644f8a4d0e5229ca0c3c06102b61b0421982a482b701840ff415780c20b0c02a80e0827b) (ReplayFast.packedGroup 6 0xd4c00b8077045a028427481bb02ad028600b844105ba0c3c81d407783b201dc2b480a1224d01de10981d90b82068c00982dd224e0c44050820700d2129c26784cd098e45940e781230a3a19bc783403b88ee1262014c0e106a6018200bc34f040200ec23190e5002e49740148ec3241a08c405f86310baa0f1c26486b1082601dc3488e1502e20a5c77a40bf817e1b2c21b40bfa4ba00a4761920d224a1b2c24c85cf0b221ac405c853502e23a1474182971c1500a61ef86330c620df401483d4802f00ec1a78201224a4974231920d1d86017c00b80bf06a6057c1ea802903a60df205fce2f1ec20a5c7c44017a4ba34fc761920d000a0f7c2d480bf03ea09b4183801682bf1abc8728ec324ba08c4192820f017e057c1c2420fa4ba34fc8728ec3241a00141368307002e33140fa847a80770d3c100925d06a6083c238803b0c620d1c20f8028841f08041a9837b069e3b0c906925d000a02fc13683071a7e118c02f801703ea0db2100c35303bb08b403041d38a2a136c31980bd1d4d057e05c82c50e7e1f6483380ea82533b6471282071dd1049e2e18dc0823718cc1944049855a293c3188a968077231c366806080230044127803b098a00bc3b9403b824e1b1c1278049083a110c008803b022e1e7c12f84a31baa4a3c2a78d59073a01ec85a870919920b3a024c24f04be12f40af403b802220141278049023600ec09482208237097c25e824f0236057e2e7864d022e14b48888f808253041c070411b822e0044221821d04be093c416811b0a5a04a208dc049049e0d3c070403b807a00ec9914049900a03bc25e825f049e16243dc80ea802300442e0809d009217c46a6811b0886355a08dc0490022170404e824f083a1dcc2c3811b02be0cac0cf8055050a1a6c1e5807b1cb907162ac83d904ea11a20afc011024f093c030411b809200442e0809d1d3e45140368107061220f40af81d28093110c10e88050022170404e81bf038a1cdc251824f0dde01249918743225a173c326805f9ec238bc0f08ee2809310742218465056e083c2c181c5046e1bbc07780110b8202740df8737049e07dc3638201216a459408d83f92212012402f914f002e2cb202fc2b70402093c00881bf038a1cdc07786ef216a1b1c08d85c1013a45940ee8237024e017c16f43f9841e160c0e281bf0dfa0fe202fc4a300f608b48518e2500be0f4426142df868e18bc2c241278022170404e81c522ca077415b81bf0e6e128c1278e931f023d84717812707a2150425f42018d8e07740e286ef002217040df8737049e19342e78f81222216b416f41dd838a00440df8737049e14b208dc62106f5004620e80110236201409f92228023004440241978402067a008c011026e1dca008c443083a0824402821d01fa00440bf883c8237110c127841d0bd2065c1048767100a087407e811b03ba00f40178152832f107406780c30bba065a310c39d07aa0fd43dc837c82bf110c20e81f7100a08740af80110802160c8df44e589ca08b495384e88c3f067c19583c50409187620681a307b914767828f770aae1472108c4230421186e1eb834307bd182e21084010732009c068860a8c3316441d686e90669168e19084e70b4613e431780370d85126e24d84f10ce619ec81144918642144424884f88c2b18bc1a0460b87ca20d2303c40b247d180e2d78516806f00dc6e34601806e21ca2fec037145d17de01b924c840300dc1004243806e090a19dc037067500be01b802e803300dc00c45f3806e21f22f6c03710e1128e01b84a2844f00dc11343fd806e0ff217cc03705f117ae01b8dbc8bcb00dc97e45d5806e36e22e7c03725c5173601b922c8b9300dc44145bf806e34ea2dec03721a116ee01b8e208b6b00dc6c345b3806e359228fc0370a3d16ae01b89408b5300dc4b345a7806e2cc22d1c03714c9167e01b89768b3700dc5d34599806e310a2c8c037146d162601b8c348b0b00dc4844581806e31722bfc037170115f601b8a088adf00dc5d7455d806e2f922adc03717b5156601b8bfc8a9f00dc5ff4549806e30f22a3c037154514fe01b89bc8a7700dc5fa4539806e305229bc037174514d601b8c608a6700dc6314531806e2daa28ec03718a1145e01b8c168a2700dc6324511806e274227cc037152913de01b8a7a89d300dc53844e7806e2a12272c0371149138e01b899c89bb00dc60d44d3806e301a264c0371675130e01b8bc0897f00dc47144a5806e261a250c03717a1127e01b8bb6893300dc5ea4489806e2f5a241c0371381120601b898e88fb00dc4e3447b806e24b223cc037138911c601b88cc88d300dc5a34437806e2dba216c03714ad10a601b8b5a884b00dc5a74413806e2da2206c03712ad0fee01b8ade87eb00dc56943df806e2b0a1eec037148d0f6601b8aec87af00dc57b43d5806e2c8a1e3c03713e10efe01b8a0e876b00dc51c43ad806e287a1d4c03714050e7601b8b24871300dc58c4385806e27921bec03716150dee01b88ba86db00dc4474347806e24721a0c03717290cd601b89fa865f00dc5c5432b806e26da190c03715590c7e01b8c1c860700dc55742e9806e3112173c03718d50b7e01b891e859f00dc5d442c9806e2dc2139cfc71f6609cc7fe42c39dbe3b842578edc857340ec654827c856722bc1e588e6856310248c08ea884b3))))) (q (q (q (ReplayFast.packedGroup 6 0x3e3a006c117028204ec006400f80060d440898f7101f20ad47838f63022e077c7188147028204ec7c1800d9d2a3af401984df014a030437a876d1dee3e2a002c4c72345000e2bb85710b720014020848f20ba436c09c809f247236648ec806b230e000c07c8355064a46bc16e852905860792002c00d0b72000c07c923902720d442b891d9000a03642c9814b0336124c92185c323160e6c08a881f1b3246bc1198529040500362dc800306a246242bb85b70ae2001406c814b033603dc921918a800b123c8f5800c800704e40018145027e148c292903b0436087c84e83ef040211241c091550ac220f2001c003000a15c400e85f5001e031407e8201207500762bb848c801f15c400181f90b8e171426c802506464a3c00784850a7a001c00e40258bea001409c802501a2080410e8567107900962b880030aee123a001c00501f248e41a882b5022e136c06c8221029603f408080250bbe170c7f18643090e11fc245839b215e0804191827d024a087402f8259165a14a402680031da60bd40158e0a804b1b1401241c58aa200d2012c0d90442052c080800503f203e491c8351056a044c2b385710aee001c2499095001e00940258397038a017c16684c10a7a1a1c1358b2d0a52080c16d82170801080e7698ee113e6384c76a82c305450716893804d8a523b4c7708793009a19a4778404d8bc242643d28669223a12bc779400583f2001416b82cb05aa17e402686950442052c07e820681f304e425180d90b26148c10180f9000a0b6416582d52316422c283804d0d2a163c0e282210296081e08086050732085c71c89f4838b04e42518523040603e416c820d211503e609c84a30a46164c06c923906a20d54109850321160bec26a86290456254c2518523064a159c36285710aee08cc09d80f9040e00f41cb8237038a264a11bc9b3125624fc1458982840f254c04f91871b32081c1de83ba840f0e5c10389968467052c40f8b2c845704e425185230426159c2bb8109035e08ac10d813b159205fa115d333077a05fa0d7c00b212a05fc09d903b035e086a109c20302720d5410942218276462410d42138946148c2b385710aee436c249804b072e04244a9849300164254109864f04423e941478ff6844312c48d24213932e0f344c1420f8e4a262c4bf420d81b20d4410641c5933e25c44d08617038908362b8857721b6003424942038272128c291859301b248e41a88355064a171c2e186432316422c14085f908fe122c2b386c50402080c4a9820d103e461c0a5420d8272128c321908b20ba122c23f85f908e6170c06c85c705020d54596813b231203e404f83bb1b3246bc103899f12fe214c18c8998840f1c947738207070626242d68984840f3f0c13b82728407128c82e848b0bf2170c1918269043a09f48c491af165a252c4a6895912922554978894e84030f8c8fd417f82fe20fc28487ee83e33c8478f84a91e3507964ee8a3f15e22c0c0e9c4332621009e0138376838b19642d8867d0c7640da07ac40b01e906ee61c8659172506e62e88a18827315e409c418f9d8a449c40891d9074105fe41f817f096e12a4735417f9cc612c480041398ada15ec02782a480c706e40318b8c81670aac06280b309ae0bf2048c4090f0500ee1328029009e0cac01d820501220a1c09c874f0299024602883cf02d2197c97092a70d5a033419b814d0c5e03840488588807720dc01d41778c360d2419f8424818f031c2128157866e169a074c5ad0a6100a690c8029022617dc0178f5301c20ccc14240df89ba0cdc2cd40d38c621ab201dc0510656033414283d30cbd00a600c81170076110c00890330052034c14380eb00aa043414240d386aa0332063c32d06860cba027c5790032013c06380d303ca044a069c0c7009e04242bc80df01d2034c221879f24a605dc1aa83150bee07bc938817e81d307c409d821a81bf031c8c280d2818f013c2bc8019018e07c42f886d0818f031c069c04f0539031e2bc802f009e0424221879f062a031c293812302a204142fb8113202639cc259901c818f110c06f80d3018e06b410e40df821215e43cf8443062a00bc02780190292054c07e81050bee044c0c781ad0c0a05fc27a84430aea3b248ec80df0e12071407481570455063e0848579009e00bc0a48105022617dc0a9879f08860c5400c817f009a012c27a846b196207d420181b70e1203a455b85bb02ae0f541fd83df04063f520bfc39f02fe12cc256900c82ff405c25c9002809f15e43fe804f0d8e029a027d14503de063c13087671bf615e436385751a1645ac876804f02bf2adc142404f9d3e03f42ff82610d5207e42158357009e108411f87ed05d6130474c40e98b4e0fd4074837082af0ccc19683de8247143c2c4410982121b140848c2b0ace16b461240bf822602647a940bd86924b82050c2930b2e0dfc0bf860880ef01dc2b39219173101de36282c68077006436840398b5a2d7a00bc6cb01c20d3c0148285019a01dc1a98325045a03ac00b84a50c6233141d4809d007600e43ec86e3222e15ac17c401780ee03ac116801704663c9c1e1834f024602846628286814302fc10680a1017a09e2091c5cf047902f605a80bd20ee4c8c2cc84c30a9215740b282ec817f00442d586c70b6211f2050c353013a168401c91bf02ea02ec39b4077869e) (ReplayFast.packedGroup 6 0x68e287810882fb00640ee417780321b4412180b302ed027e116806100321b443ea85550052176c0be8073222a004c04f90632051027e76b8f4703c2388c04f84cd094e3d2436e8f548343172477e418fa10245d418e4181868a0d2c1ef40c5885e10c42b780c506e1038e81d821d195a038c15b8c8c81c7353441e80e282ff1f841c940818102042202cc0c100b2138a0b8c481078212920b1c5170b5a0c7a0afc4d102fe04220adc4750211017e759805f1df500268ac800882870d742a1835e825f16bc2e040f9856622c206cc3cb1755030606083d307a2127a060c3d7079e0fea05fc0f908f612940b8853e816303047908f1909563c72054d2390155025e04b84f70b62153a04bc09709d20c0c1e187ab0cb233a204bc25301e216c488183c30911023e363808f00c2025c85a8111027217dc42e40978ece175c1a78017050a025c0478709087e17dc0898f4304a6067a04bc08f03b9024e054810e811f000c0479033088a461402a85b10279023e049808f083649bc097800323e2057a049c84900320fbc001841b05c6036417285ef24de04bc134815a811f212422283ef083649bc0978003011e024c04b8267016203640a180bf02b7433414240bf860a09347f184f10936048c05f40fb846a1a3431a828281671b14000c3730d52113c8a0875b0552000c18e800101f61084059815b00e613b42b1800d80a204f42c480eb001a0a120adc2bf0c15051611384d2827f13741df84d310a21092036d14500da3a7a09dc13b093e10241d4413b880a103c1df413982b604f2094c0b9159d04960eb8180820b006403040f98bfa081207bc4390eaa0a7c0d04087884607dc1b4844b0df240a48d083b90c26021c70140d187a2031e03d8128818b1b1c14380c7045a0144102834d0189031e0828060818b01443b392e1065503060f884b5095e3c5a052c1a3034a29da04ccfeb0cd63fb204ac095158a2c3204ac6310c5e2aea046c3d507be0e14428837c810f0c5c8d04085888e0e9a035c0290641018e116820480bf165c2708d7c80af015c02f901f0952403a02fc4af0956402a02bd015200a12d480c4053869a1b92027c3c9079e15ba026c49f09ba14e4406855a80674a9c23d880d0af900b61b88335215614da015c49f077e14e495384dc8053015c13280290862485401680cc80530994014802d005600cc00c85a7009a0cd40b1859f0a9615fc42286d0809b00ac01685a704ca4854132802b005a169c83387db0e2e00a401985b30cce167c75480530a6d00a6019802b005a031c00c8029009a017c2d485a7084a132421883cf0a5607cc4f783790b9e1934027405f8066014403182650c6200cc014802b005a031c947805f0a9615ba02fd28f0b66105402f406384ca18c40268033005200ac01680c709c6167c252928f086206d4240404d805200cc00c87fd0da100a6132806b006600ac01680c70052029c0268063065e127c1df825507ad018e3188063066a0ea41e782490e39013620a859f08f612942718431048100a6132806b0c6201340148033005600b406380190bce1fcc8a2864b107a40a4114804e80d701340148033005600b406380190b4e1094264843100d6179c2e985a9079e07ca035c4c9084a096c4f792e10b51013e0178f50809b0064016864d0b9e00bc019802b018e3d4201dc3370c2a01aa016c029005a00ec251857b009d00ee0ec802b007637ec02b85b304ca102c01680030066090c2e4923f0c2a18bc2ae8df106f900ee02b802d005609943b384a30076021441b804c810b0a6c00191450b1a109c06a81bf06610136042806b0c2a18bc19b804c810b102c19a83ad07520cdc218862f00bf0f3c91f403b805a006481485ef005643a2016c03300a240bc143800301b2017c015832b005a021404380330075021e2d98b050409021600182650056036402f832b00d618a4235840b0066090c04285b308b60b843af40858f5200a2035c40b0d6a1f743738699070e0fd2016c00301b200ac019802c80c7102c35a86ad0fba05a4373869906e100b629084a709b6006408b814f02a603f404a82431e9a1b442289145005a049479c84670a3e3d2a02fc085009d016625283cd0819015e019805080a715cc01d404da5c2130a019c6c7005100b654486be80570984014402793c22c3c4a984cb15e9009626e83bf09a614e4317816b0d59003620581b880070d5400180190da200340fc8003005e3a7c22880fd0202009c142828d224d0036001813906a20d54192800d205e014401b8285027a0c94195828707a60ac4117801d8aca0532006c4a300a20994006800f87a60a12006c037081611543af87d319fe1622001c6c506aa0d44007800d00c603e400e83d3000600940dd4003801e0074006800302720d44291908b0ace15c416c8577013206bc0c7918705b900961a8835500c60c9422e875f0fa61b24012865900ed009667f8c5a803b003400786c500ee196458b400f86a20034362808d0ace16bc577400d8d8a0d440898003056a045c7b88d43001e3d8c0068f83028e04fc2928e311d7a4ccc0298f79095a00747a1925f07620ecc1bb9127004900367b18d4306a20ad408b800d1c6212dc00e8f431022497c1d883b31ef20ddc8938059004b22d4799401d805a0ad402b827f010e22d43758f3320f60b5c16c8e950496)) (q (ReplayFast.packedGroup 6 0x1f6439f882b0462051c018406b80020152018c03101f601ac01484e680d703ec03580290be501ae00180fb002a0c940358019005201242da860680d7006403540fb8062014400c805d0ffe03aa018c0150032000c00b8029006203ce0a0849109f21444216838b0fb100c600180cd003e000c00c80150b9e03ac1428325002e0a8420a86b50fb21cfc3e5882b006210ec3e887550e8a089407d858b0caa195c0cf832706ca0d9c07940158032005407540df9ae63aa200ac0150c62017600180cc802b037c0018029002a109421685b10d8e0b2200ac0df002a00a402e85bd08761b1c273405d802a0434001805d01be064c02841378fb61c5c09b858b0cb20ed470b847c83271ad417780290d8e04dc2fb858a826f0f742d8839c81bf00a400181370c62037a09bc42d0b620b242d7819281bf005421883251679005606f8003026e10cc00a4137802e014208ec3bf1c2e138a086c083005d027e29885af0859007e00f80010aca066a02ec417082a27ba00fc01f00520064001809f0aea017429c409f803e027c01485eb03a2068200fc6c7002e00bc20c80290032000c2de819b19a20474118839306c2043417382c9003e0ed2086c1370b620f74216810d0a21027e014802f013e1b1c0cb819b8052151c2d88532832f15d424a411d823a14442d883b4823b047417381378b620c8208ec80f059216c4216409f805e00a400c8003064a06bc09b8447023a14e428b8575013e138a08ec05d0aea0a1c075811d08660f7421685ab07a6324202ec53500ba104a08ec11d08b61d8438687630e621d7c3888b3d0dee21643148165016a0e5c11887e1061a15cc251808d01020f4c14c91fd03d104de0178cd1026e151c2d78580826f112410e903b037e04dc4214193800214c2084c6170211064625c810880ff01fc084418f8a3604220c5c4b70211061625a810882eb12c40844173895e04220b8c4ab0211055e2548108829f12ec0844149a122063a0a3c36907250506008813c824f062c15c4125822e0492050c1750141048e22982ae82071aec0b940f783de071203bc0770051008e1ba802281eb045c05540ed8d9205f205dd2190b0d02c61e98087879e0f2456a40098e4a083c4a740018d8a15940e4800900c2021c2288d0b00021b1c9448e9f251e013c05d80b1242502ee000808708a24a240e4928f009e028c05f8ed881634a3c0278061069a40bc3ac8f46810f072400480610d82000436380bb010e02c481781da816301841a680ed01621172076c0c1094502ee0e480090d82000436380ab010f04ec030834d010a10cc058845a810b0c8428884e50a8d013607684e88057173c326835b1ea1002600086c700320134004856500550026014813d0866000408b808704ca013405d8205005e0214363813b2166002447f845b10aa103430d81bd034d0026219875f050e485400440bb8d8e0004026813b010e113c014802f0ada014402782050b6a116407680bb09022c142be40bb86c602ea076c5ab160a144205dc75d01ee0caa026c001010e02ec36380292166196c13285650ada006402680ed04e20b42076c04f01da08142da80f508d2061429d40f5901a0532076c04f094a16a429f81b10901013e0278170809b013427140858396040c13180848177021c859865b0cba113c000802f017603d405d81c3048e064400c802f0ad21464076812307ca0edc18d8149029e459c8da85268247142c87282090c9a47542fd40f5889e0ee42d283e506de091c0a4814f0e0a0822043c019010e03aa06fc0290279021e04380e081631d7c3e98214810f072400c80010d321d7c3e985650429016e19d8156806b173c9764015a42a0332000c6c503ba000435f83e3002a0fb41ca400180b6000401a86c50bd9016e36280010ada1b1c3e081af247a17240cb8fb4800300d42b686c5002a05f436385692166000408485650ca605dc075840b01ea016c2d4842908260f7c10889ef07a6178a02dc02900b601763ff854680b718c420586b500ba1f6c091871704220cac7548286806b1b140e4401f882e007c83340158ad21b1400a80258052077200ac6c503ba15b400a90b3004a0c4436386c5211200042b2810900b602ec8ad808722c605dc01a8496804b0054362800121661b1c22781090d721764012856d00b705f40bb85c91fa2185c02bc3d707ba0f543ff83de804b0bbc2aa830b062615b42e48eb51a56004c79d8f65071a183402d86850d3e1f2439782dd04b90056362817d0ada00940ee802900ae15946cc80b12112465484985c301c2005406f82f321b2000c0a38141024e141200ac19b002a064a06fcec5050902c62b286c50ada07740148057021206d4058836b21e6037a0dac0570ada1594084844b0ea2070c01a80df8e2a0e82058cd990d8a02c41f1838f0f9a0b7414240b18d2e21a42af40578d8a009401dc08303b9009636281dd0ada1b14293810902ca05f436385550052159436c8025010e05e40c4805702be073401d40578a4e0424091817d21124c3c02b800304861e8202bc64d0b9e402480d84b91ce100ee09180570e3602c41d1819e804b128c2d180250866186481384090e221d7c22d803b01bd06be1ab800306b904561a48343066e2aca03ec07d0211026624d84f1013213c433786751fdd006e033919b20f9005600d80150229) (ReplayFast.packedGroup 6 0x1acc27586f302b207040fe80e2809b2aec0ad8abe8093428c2a68126808b140c820815f06be0a5201cc03900ce08ec54590b08073086c10e806507c6356201bc06101ea0caa01ac01100a1007e91c88b6801b01341434003801a15c402480b5006a302c00f80b50092011401b8a9900ae2aa404580b50092011404287e500060f4c5224003800602d4024804514aa101c19284570ebe1f4c37f90bb14de020c5494037801a007c01b8083086602d40248003064a03b43628039074a101c3af87d30b6231a408d86b4807300e45b64037816a01245e38037018a10cc042832502da0f3c3d387610e1a07ac04283cf016a0124006857700ae020432f8b1e806f03142198085016a0124001800d064a2ce40b683cf0f4e1d8438681eb00de2b0200fc0b50092000c05e803701be007c0498433189202d40248085000600341928e170e2214ac3af8b390e421b145e94093803e024c06f401f81be000c05e8037016a01240428045001a034c54c8a450aee007a069c0bd0866037c0018037010a012405a800d064a03842bb80ed01a6317a070d21503a605ac5b340df816a012451340d39c2e007c3888b1f0d8a1d7c12b8b20818b02d40248c48817b012401a8c0b016b159c00640b39c4e061471640a78166029c0c581851cb102ce7f88e5703223fe2053ce53029e3fca04fcf2103163c6a037c577010101262d78049008a015c54f4049813e01144e786af014e02140228003064a01bc0598049016a10d430383d3079e28f205ac04501162a82059c06f001a165c2aa8085008a000c29180d70fe61b142d68a7514b61d4c3a78a6915321dc4525820b10c6052a053c045006a00340c380ed013e029c1b480b3016a01144e740b581da0114001800d064a020c6688195084644840248a9902ca02d497687d70fb21e2439f8545072608c41628a4f0aee056a059c045153d029e0768555010a0764022800303a2029c4e98a7d01060f240d280490c9a3c52053c04501da000c0068325014e020c02486c50c222cf2053c5ad0d8a275204fc09301da01bc0428003006a2d44022800d0ae215dc54c816b003e29240698a3a8127022c0428045006a2a045368b1b1541022e362800c810b00342bc808b0216024c00180851371024e022893e811700d44cb40858ffe258a037c045006a2a0202bc6c90019007e1e9801e808b486401a81ae806f10240e3402d825a00b47b681571eed00b60c281731ed1005602886c101d60114030834d050e00042e081dd002a1b04007844b198a13ec2d780371d3e342c0db817b01de194c30984f304a201bc0168431018a169c1a092a70c7a024c29b402d850e102422d875d0ebe1d1438883010aea00b2022c0150d82003c000802901be17b401480a7001a0a1c09e8409159a1ffc3af85af05c214c200ac6c1001e00043b38057001a048c02280df002a04f202bc00f0ece1b0400085c10b5e00de2ba8084801f0a1c1958051001e0184031834d25c1003e028800f0656000401b82872432030402b8205017a0f7202bce4f0ebe1c442d78b57094100de00781dd243200340be800101660a1c19585d90faa015c13181cf222a05840bb808b1e8e3b5c79283d302d61f8409f85530a71003e01b832b0002027c0ee8029001e03ca04fc059006f0a1c01b8051005201842df845d0ebe1c4404f86c101d5027e37b810d009b05a40314037813e0a1c084800101c2139c01b804c81c3180c07083370b5e074c241816909410426360800101bd027e143817d03ba0004014809f01bf037c190409f813e03ce28b85af09cd027e20b8037192211643af871f013d037e2d78512817301f40f44091887a196419c90390cfe0f6c20887ad09d21d1417f90a480ff00640318033021201f40b4807f03c603aa03fc117034a11ba019c11700321b2c36085650b82058c1a685cd012202e411c905d0b5a01fa00cc019006611ec29f84a5254e11e2019c0190066018c030802909d203cc2d884a100020ff2019c019029a00cc2c8840f1c2e1c643ee82148033006403086cb06560534028861f050e0d3406f412d9eea3dac0b88f7e823b1b3c195411993760436362832a82171b24195404f809e156c1e2849e82130f141e883d881f73d6c7ae81751c49036600480d915ca0f1456b40d993160362066c08f019903ce2d784e8813b02742e040e5869a01440478180811b0d2c1a68af480ff17341da82e90c02320202ec5e509fd002e0058492806b1b3c006403180fe01f4206402f802204b409880b50a1a4c8c7cd85010216046200fc0810e1500563ff85af16bd003600c80eb005e00c400f8877001a005400c8003064a173c01a808d0af61f6408486e30d06068c2c4401f803e003402e80150032000c25185cf0c9a00d40148d3f0fb21f6c39f87171d52039401b921481cb00bc018800d00ba101c1b48325088e0394143400d8006033400c80eb0006005400c85cf005200bc01884150d6a1f6439f80fb10ee0034928814501e616c436382e905a60ed2006c015003200a400b800c81f7000c00a80190b9e007c20a86b50fb61c5c3ec873f0c9a34fc017803106d20c9407d8017065e047422380e58846039207dc003002a00642e7801f082a1ad43ec873f005200c492880fb028a03cc046843b0b1604dc329902881f700bc2118003002a00642e784150d6a))) (q (q (ReplayFast.packedGroup 6 0xaf4153869d06b1005e0b7868f0d160d8c204842f07c20ebc111869d0da5003e006832b0d82045c0558055069a05f4229813b050e003c00a85cd08b61d7c3888117040a42ac2d6801d0b81003e09e8117069a0034219800f080a116c3af8711002e17041958023050e42ac2ba814c802f0034195800f08660d34202845b0ebe1c4408b80ab050e42ac00e400f82fa0812006c1170072005c0288017045a0064426875f0fa600343688035001e15cc42687610e1a01f40c780b90582014a007c22d04290036007800d002a49f4116802e801b08b400b8019109a1d84386875f0e22003c93e8287001a00942b980328033076402783cf002a13a2007c017001e08b4060400f802e003c38687610061003e0b281eb022e00642e0816503b2003c03d861d03cd00ce03e81ea801f006c00b822d003207640198035001e00f2019c22d00c60a1c00b811700321704368802f002a00cc82e81250b5e139c094842c8067006411680170da2045c0178015050e17042d784e700ba13e200bc1170032170401b8117003200cc01d80170b8204f411681d9001a3b5c00a803f1df606940cf403d807e451200bc6c7002e00ec0198063050e045c00c85c116ae1c3c3a681330b5a00542a781a50e560e7201dc117007300640974033822e00642e081d9002200ac01985eb03a23bec01bc34b0d8e0912018c84d00a10066018822d002a0064010801b005d0066018801503b208b40088019050e067c2b9807e806300c409e403380561fe2018c5b100d500be0ec82870066018a015c6cf08c2005c19280110056023c81786c7006e145408b81dd05de1b2c008802f06420f74181862f0122025a017c11703ba0bbc01886cb01e216c401782e70912047c37d40318d9e045c018809d065601f403d86cb0ae607741fd83d50e9e0e22018c5690d9e15b4018403789f216c4174403580020a92015c00302aa005a014c04702a5005601486c70052006c00a4029805200dc365802b03ba12640308011006a047400680d107a900ae01b802b0022159401c808f0656150401480610b82018c00685ad01a20e7201cc03700220a1c01c8029198a018201cc2c9005615940744037806a00a403086d103ba006c02c810b050a003406340358aea00ae00d8035005600a40ee80a3017e077402c8ed8806b11240db8219251e00a4030802b03ba03d400a81b7006a00a42e0806101ca06dc0bd826f061e3d2c77d8557002500d603080e518fe17dc08992db033207d42bd81b30a5e0eec3e18fe48057004401482870d9605340308063254e03aa012ca99215613a2010c0010da1006e00d802100760084014801100420184046801b205e00940608be0804b00dc010c01b004202ac00d8021205e168401c80250f16482422f80cb04fa0fb4015818d0b7205fc01a821b00e2057a01ac07502bd00ae00d85a1004a008422f878b2412032c144802b0436043c2b887fa805715c488440258036008401c902f0b420f8c1f383eb043e375410e80250d66015c96d81c102ba13bc02d814902bd00962dc8423003646d41f1821d02b2012410f83e7004200e481785a10022159c02240218006148c06b850b0206179c3f9815307c6194401e827c8037006c01080a90b2e067405090b108be033c06181ad0111008600d80f5003f00a4030401b80560094015819502f2062400f8003098a1814307801b0b72054200fc02b032a05e43c284232412128c008803900b600842a187430192007c10d80ef24ea00d47a38e2303be017a01ac08d006a389479d827b115a0cdc458401f8a8600e400882b700e6007c04680351d6a3cec17888ad04f6389201ac8af01f1007e01c8e2300ce007a010c05b005606540c48785084648242cb801103ee008403280e7194634a4056913a8057128c01a802b0086019e2bb807c80b700440a14043822e00e4008808d1c46016c021835e80b73894026c0b101b100ae0088035011a045c01584a301823d1c026807b1c4a075421380bb035d01362518011018200d408b920506f900d601584a3006a013401480d5224a033c001801100de1bcc03c806d1e8d013601a802b0022013406d929700ed013603080390b2e00d401584a30de6007c4148065220e02bc10f83f32212117a00fc0610022007c159912705ae3d1a01ac02b002200d40268061052222c402d80210a860cdc4564021867a441c010405b80220134015803500c201e406d929700cd013601a80790056004406a9125224e2bd490c802b01aa045201ac02b0946013406a921900de016c01a406f81aa449406780110b2e1bcc0378e2500db449c04380d8809b128c0088061007201340218e25115e0362026c0610072004419e859500cd00ae0089073009a00ac816803900ce01b4015902d009a41cc008807786be0eaa036c02b205a013401c907309460044046835f0c9a388c7a8807b012900ae0269073094600440608061011a1b440758e9f00da03bc03b874f010216742e582f7020e00aa03bc0c107f6127c03b84c281030e2429c854900ef01ec28a86e4809b00a40019073094648e42cb920921622b6410583e3020203f413e8121007a012c0a985250c9a0aec03b8e231e9202040264077a472004490c8077022a0ffa037c135043e086c0f6845e80cf165c3388325041619340c140658b2e07fa02bc59701ba) (ReplayFast.packedGroup 4 0x8c00d81cf00e60eda00dc3f107ee0ee2005c0150042005c0054001802a008c00080210066462400691d908e6449c01340018042001c019801d006a07dc000801b0052176c24985c721da13f201ad1d901ee04ac2118146803b005401a8033231200848ec8023107a074424792430036003400e80f7072e002600480fa806b00cc010804723d6124c2e390ed000e005427e81f900460742019d333005900be017809f0322053c78c403180320044249400ba12a12742e1800a805f386c70c81851c3900063d18000805748240004029a1620002012c5930001008e2bc8000804315c4000401f803e008473a81851cf500860c8818b203d007e8078e67029e402a00ed33d0a0900662dc8000802f15dc00040158ace0002004c04d0011003e3628000801b1b3c000c0010d8e201c00a4001801a000400782a4802b003c09e400d801a0414368401180060104014400f803e0036006832b001e1b2c0088287002a33140754015819a003a008c0e5001e045c01580110d8e11b422081110272044c2fb8ece801f0144116820508a6003c3688035002a067c229800f0042045c00686d10d72046404e82870b8203ac20483c11e561d7c3e987110eba1d342178363234e207466286f710b208941f0868b0d1e18ac0b78167016e005c0d580ff0db6)) (q (ReplayFast.packedGroup 3 0x31fa003c0210046005400b801b0022004c0008003000e002c8ec800d0926490c2478397003a41ac0048dd50ed208041ad80988013026c004401d804a171c27784fd195a43b429e844d25b6086a009c00723b2012c36c84932486171c00991df09f9004e012918b04fa0f8c984802b0145000600880170892000410e40118046000c00a85c1002e002c00080130022155c7ad8f751eee0e8c0a78e290082026c03483bb014a2632008cf011e0a05cc78140038006005c010800f0022490c018906b0131006e00d802323e6005c01091d9002a07e40e883e907ee0e446828ce51a3e06a4695401b83f60fc41fb81f9002a) (q (ReplayFast.packedGroup 1 0x8c08c86b902be1f7c00f83bb10d500160008017002a00140164003814e077c0598e2a800300640078023002a00440008003000e20f410d821d089a) (ReplayFast.packedGroup 0 0x640008017000a057c999802f0006005c00a8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29751 : (runProg 6 (evenMask 217) (s29751,get4 s29751 0) p29751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h56 h80 h84 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4126 u84 84),(R Z7735 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z692 u13 13) u16 16),(R (R Z5119 u39 39) u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2577 49),(R Z6680 u122 122),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z161,Z4668,Z161,Z161⟩,⟨Z998,(R (R Z5260 u39 39) u103 103),Z998,Z998⟩,⟨Z1751,(R Z5988 u92 92),Z1751,Z1751⟩,⟨(R (R u56 Z2865 56) u64 64),Z6887,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z331,(R (R Z4860 u39 39) u103 103),Z331,Z331⟩,⟨Z1171,(R Z5377 u84 84),Z1171,Z1171⟩,⟨Z1971,Z6220,Z1971,Z1971⟩,⟨Z3399,(R (R Z7298 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z497,Z4981,Z497,Z497⟩,⟨Z1323,Z5527,Z1323,Z1323⟩,⟨(R u109 Z2315 109),(R Z6444 u123 123),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3677,(R (R Z7463 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4265 u84 84),Z7808,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5163,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5753 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2714 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4774,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1044 29),(R (R Z5291 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),Z6038,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z3022 u60 60),Z6951,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z360,Z4903,Z360,Z360⟩,⟨Z1198,(R Z5407 u84 84),Z1198,Z1198⟩,⟨Z2069,(R (R Z6296 u16 16) u80 80),Z2069,Z2069⟩,⟨Z3491,(R Z7371 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z518,Z5011,Z518,Z518⟩,⟨Z1369,Z5566,Z1369,Z1369⟩,⟨(R u109 Z2364 109),(R Z6488 u123 123),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3774,Z7508,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4423,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z5199 u84 84),Z927,Z927⟩,⟨(R u93 Z1581 93),Z5806,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2778,Z6810,Z2778,Z2778⟩⟩,⟨⟨Z270,Z4799,Z270,Z270⟩,⟨Z1116,(R Z5321 u84 84),Z1116,Z1116⟩,⟨Z1848,(R Z6092 u122 122),Z1848,Z1848⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7082,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z391,Z4932,Z391,Z391⟩,⟨Z1215,Z5445,Z1215,Z1215⟩,⟨Z2156,(R (R Z6332 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3533,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z551,Z5042,Z551,Z551⟩,⟨Z1414,Z5620,Z1414,Z1414⟩,⟨(R u49 Z2505 49),(R Z6546 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3852,(R Z7583 u92 92),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4592 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z962,(R (R Z5227 u39 39) u103 103),Z962,Z962⟩,⟨(R u128 Z1641 128),Z5845,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R Z2835 u120 120),Z6840,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z293,(R (R Z4830 u39 39) u103 103),Z293,Z293⟩,⟨Z1140,(R Z5350 u84 84),Z1140,Z1140⟩,⟨Z1940,Z6156,Z1940,Z1940⟩,⟨Z3328,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z447 65),Z4957,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,(R (R Z5483 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u108 Z2269 108),(R Z6392 u122 122),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3616,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3616,Z3616⟩⟩,⟨⟨Z579,(R (R (R Z5080 u39 39) u84 84) u103 103),Z579,Z579⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5667,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2523 49),(R Z6594 u123 123),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3881,(R Z7661 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4148,Z7743,(R u1 Z18 1)⟩,⟨(R Z718 u80 80),Z5133,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2588 49),(R (R Z6704 u122 122) u123 123),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z165,Z4736,Z165,Z165⟩,⟨Z1002,(R (R Z5269 u39 39) u103 103),Z1002,Z1002⟩,⟨Z1756,Z5996,Z1756,Z1756⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z6934 u16 16) u80 80),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z343,Z4871,Z343,Z343⟩,⟨Z1177,(R Z5383 u84 84),Z1177,Z1177⟩,⟨Z1975,Z6238,Z1975,Z1975⟩,⟨Z3427,(R (R (R Z7305 u16 16) u80 80) u123 123),Z3427,Z3427⟩⟩,⟨⟨Z502,Z4990,Z502,Z502⟩,⟨Z1332,(R (R Z5534 u39 39) u103 103),Z1332,Z1332⟩,⟨(R u109 Z2323 109),Z6456,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3710,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4280 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5167 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2734,(R (R Z6784 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z4783,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),Z5301,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6050,Z1819,Z1819⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7053 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z369,Z4911,Z369,Z369⟩,⟨Z1203,Z5418,Z1203,Z1203⟩,⟨(R Z2078 u103 103),(R (R Z6304 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3500,(R (R Z7401 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z531,(R (R Z5021 u39 39) u103 103),Z531,Z531⟩,⟨Z1380,Z5580,Z1380,Z1380⟩,⟨(R u47 (R u45 Z2385 45) 47),(R Z6502 u92 92),(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,⟨Z3799,(R Z7517 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4476,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R Z5206 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1591 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2782 u120 120),Z6819,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z281,(R (R Z4805 u39 39) u103 103),Z281,Z281⟩,⟨Z1121,(R Z5328 u84 84),Z1121,Z1121⟩,⟨(R u108 Z1855 108),(R (R Z6110 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7089 u116 116),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4938 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1219 56),Z5452,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z6342 u16 16) u80 80) u123 123),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3564,(R (R Z7424 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z557,Z5056,Z557,Z557⟩,⟨Z1419,(R (R Z5627 u39 39) u103 103),Z1419,Z1419⟩,⟨(R u113 Z2509 113),Z6556,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3857,Z7623,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z984 u84 84),Z5234,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5862,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2841 56),Z6848,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z297,Z4839,Z297,Z297⟩,⟨Z1145,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1145,Z1145⟩,⟨Z1951,Z6178,Z1951,Z1951⟩,⟨Z3351,(R Z7209 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z471,Z4964,Z471,Z471⟩,⟨(R u93 Z1281 93),Z5489,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6408 u92 92),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3620,(R (R Z7444 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5087 u84 84),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),Z5679,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2527 49),Z6612,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3990,(R Z7665 u123 123),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4192 u84 84),(R Z7770 u116 116),(R u65 Z23 65)⟩,⟨Z722,Z5147,Z722,Z722⟩,⟨(R u29 Z1507 29),(R (R Z5731 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2613 113),Z6736,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,Z4749,Z174,Z174⟩,⟨Z1006,Z5278,Z1006,Z1006⟩,⟨Z1761,(R Z6008 u116 116),Z1761,Z1761⟩,⟨Z2965,(R (R (R Z6940 u16 16) u80 80) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4877 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1181,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1181,Z1181⟩,⟨(R u56 Z2044 56),Z6258,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3452,(R Z7332 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z506,Z5001,Z506,Z506⟩,⟨(R Z1354 u92 92),Z5546,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R u109 Z2328 109) u111 111),Z6464,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3760,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4292 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5178,Z883,Z883⟩,⟨(R u29 Z1555 29),(R (R Z5789 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u56 Z2749 56),(R (R Z6789 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4788 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5312,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z6066,Z1825,Z1825⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7069 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4920,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1207,Z5426,Z1207,Z1207⟩,⟨(R Z2082 u120 120),(R (R Z6312 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3512,(R (R Z7406 u16 16) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z541,Z5028,Z541,Z541⟩,⟨Z1400,Z5596,Z1400,Z1400⟩,⟨(R u47 (R u45 Z2398 45) 47),(R Z6516 u92 92),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,⟨Z3829,(R Z7552 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,Z4520,Z88,Z88⟩,⟨Z936,(R (R Z5214 u39 39) u103 103),Z936,Z936⟩,⟨(R u93 Z1595 93),(R (R Z5823 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2786 u120 120),Z6824,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z285,Z4812,Z285,Z285⟩,⟨Z1128,(R Z5334 u84 84),Z1128,Z1128⟩,⟨(R Z1867 u116 116),Z6122,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7116 u123 123),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4942 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1230,Z5462,Z1230,Z1230⟩,⟨(R u108 Z2177 108),Z6356,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3582,(R (R Z7429 u16 16) u80 80),Z3582,Z3582⟩⟩,⟨⟨Z561,Z5068,Z561,Z561⟩,⟨Z1427,Z5638,Z1427,Z1427⟩,⟨(R u113 Z2513 113),Z6570,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3873,(R (R Z7637 u92 92) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4628 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,Z5242,Z990,Z990⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2847 56),Z6858,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z308,Z4848,Z308,Z308⟩,⟨Z1154,(R Z5363 u84 84),Z1154,Z1154⟩,⟨Z1960,Z6198,Z1960,Z1960⟩,⟨Z3372,Z7261,Z3372,Z3372⟩⟩,⟨⟨Z478,Z4968,Z478,Z478⟩,⟨(R u93 Z1293 93),Z5502,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6416,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3639,(R (R Z7449 u16 16) u80 80),Z3639,Z3639⟩⟩,⟨⟨(R u108 Z600 108),Z5097,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1491 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2531 49),(R Z6622 u123 123),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z4027,(R Z7689 u92 92),Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4232,(R (R Z7785 u116 116) u123 123),(R u65 Z27 65)⟩,⟨(R Z771 u80 80),Z5156,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1527 93),Z5742,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2652 u60 60),Z6769,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4760 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1010,(R (R Z5285 u39 39) u103 103),Z1010,Z1010⟩,⟨(R Z1788 u39 39),(R Z6020 u122 122),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2972 u60 60),Z6946,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z354,Z4884,Z354,Z354⟩,⟨Z1190,(R Z5398 u84 84),Z1190,Z1190⟩,⟨Z2048,(R Z6270 u116 116),Z2048,Z2048⟩,⟨Z3458,Z7354,Z3458,Z3458⟩⟩,⟨⟨Z510,Z5005,Z510,Z510⟩,⟨(R Z1358 u122 122),(R (R Z5560 u39 39) u103 103),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2360 109),Z6478,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3765,(R Z7495 u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4350,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z5186,Z906,Z906⟩,⟨(R u29 Z1565 29),(R (R Z5795 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2768,(R Z6800 u116 116),Z2768,Z2768⟩⟩,⟨⟨Z261,(R Z4792 u84 84),Z261,Z261⟩,⟨Z1107,(R Z5317 u84 84),Z1107,Z1107⟩,⟨Z1834,(R Z6080 u116 116),Z1834,Z1834⟩,⟨Z3211,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z383,Z4924,Z383,Z383⟩,⟨(R u56 Z1211 56),Z5437,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2121 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3527,(R (R Z7411 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z545,(R (R Z5034 u39 39) u103 103),Z545,Z545⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5609 u39 39) u103 103),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u128 (R u108 Z2478 108) 128),Z6534,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,⟨Z3845,(R Z7572 u116 116),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4558 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z955,Z5220,Z955,Z955⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5831 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u56 Z2796 56),(R (R Z6833 u92 92) u116 116),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z289,Z4816,Z289,Z289⟩,⟨Z1134,(R Z5342 u84 84),Z1134,Z1134⟩,⟨(R Z1920 u103 103),Z6138,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3320,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),(R Z4950 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1250 u84 84) u120 120),Z5475,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u108 Z2217 108),Z6366,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3596,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z565,(R Z5075 u84 84),Z565,Z565⟩,⟨(R u29 Z1468 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2518 113),Z6584,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3877,(R (R Z7641 u92 92) u123 123),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4647 u39 39) u103 103),Z141,Z141⟩,⟨Z994,Z5251,Z994,Z994⟩,⟨Z1736,Z5974,Z1736,Z1736⟩,⟨(R u56 Z2856 56),(R Z6870 u116 116),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z322 u39 39),Z4854,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1165,(R Z5371 u84 84),Z1165,Z1165⟩,⟨Z1966,(R Z6210 u116 116),Z1966,Z1966⟩,⟨Z3385,(R (R Z7294 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z491,Z4977,Z491,Z491⟩,⟨Z1311,Z5516,Z1311,Z1311⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6428 u116 116),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3645,(R (R Z7457 u16 16) u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5107 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5693,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2558 113),(R (R Z6664 u116 116) u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z4084,(R (R Z7706 u92 92) u116 116),Z4084,Z4084⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4128 u84 84),Z7737,(R u1 Z4 1)⟩,⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5122,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1500,Z5710,Z1500,Z1500⟩,⟨(R u49 Z2578 49),(R Z6690 u122 122),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z162,Z4706,Z162,Z162⟩,⟨Z999,Z5262,Z999,Z999⟩,⟨Z1752,Z5990,Z1752,Z1752⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6906 u92 92),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z332,Z4863,Z332,Z332⟩,⟨Z1172,(R Z5380 u84 84),Z1172,Z1172⟩,⟨Z1972,(R Z6224 u122 122),Z1972,Z1972⟩,⟨Z3417,(R (R Z7299 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z498,(R (R Z4983 u39 39) u103 103),Z498,Z498⟩,⟨Z1327,Z5531,Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R Z6450 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3679,(R (R Z7464 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4274 u84 84),(R Z7833 u116 116),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5164,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2719 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4776 u39 39) u103 103),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u29 Z1051 29),Z5293,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨(R Z3023 u60 60),(R Z6953 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z363,(R Z4905 u84 84),Z363,Z363⟩,⟨Z1200,(R Z5410 u84 84),Z1200,Z1200⟩,⟨Z2071,(R (R Z6298 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3495,(R (R Z7398 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z519,(R (R Z5013 u39 39) u103 103),Z519,Z519⟩,⟨Z1370,Z5567,Z1370,Z1370⟩,⟨(R u109 Z2365 109),(R Z6496 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3793,(R Z7512 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4439 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R (R (R Z5200 u39 39) u84 84) u103 103),Z928,Z928⟩,⟨(R u93 Z1582 93),Z5809,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2779,(R Z6812 u116 116),Z2779,Z2779⟩⟩,⟨⟨Z275,Z4802,Z275,Z275⟩,⟨Z1117,(R Z5322 u84 84),Z1117,Z1117⟩,⟨(R u108 Z1849 108),(R Z6094 u123 123),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u128 Z3293 128),(R Z7084 u92 92),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z392,Z4935,Z392,Z392⟩,⟨(R u56 Z1216 56),(R (R Z5446 u39 39) u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R (R Z2157 u41 41) u44 44) u46 46),(R (R Z6334 u16 16) u80 80),(R (R (R Z2157 u41 41) u44 44) u46 46),(R (R (R Z2157 u41 41) u44 44) u46 46)⟩,⟨Z3534,(R (R Z7419 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z554,Z5045,Z554,Z554⟩,⟨Z1415,Z5623,Z1415,Z1415⟩,⟨(R u113 Z2506 113),(R Z6548 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3854,(R (R Z7585 u92 92) u122 122),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,Z5228,Z979,Z979⟩,⟨(R u128 Z1647 128),Z5846,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6842 u116 116),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z294,Z4833,Z294,Z294⟩,⟨Z1142,(R Z5351 u84 84),Z1142,Z1142⟩,⟨Z1943,(R Z6164 u123 123),Z1943,Z1943⟩,⟨Z3335,(R (R Z7197 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z455,(R (R Z4958 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1255 29),(R (R Z5486 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2270 108),(R Z6396 u123 123),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3617,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R Z586 u16 16),(R Z5081 u84 84),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),(R Z6596 u123 123),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3975,Z7662,Z3975,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R Z7746 u123 123),(R u65 Z19 65)⟩,⟨(R Z719 u80 80),Z5138,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2589 49),Z6714,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z166,Z4740,Z166,Z166⟩,⟨Z1003,Z5272,Z1003,Z1003⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨Z2953,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2953,Z2953⟩⟩,⟨⟨Z347,Z4874,Z347,Z347⟩,⟨Z1178,(R Z5385 u84 84),Z1178,Z1178⟩,⟨Z1976,Z6246,Z1976,Z1976⟩,⟨Z3433,Z7310,Z3433,Z3433⟩⟩,⟨⟨Z503,Z4991,Z503,Z503⟩,⟨Z1333,Z5537,Z1333,Z1333⟩,⟨(R u109 Z2324 109),Z6458,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3756,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5170 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1536 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u56 Z2736 56),(R (R Z6785 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4784 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5302,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z6054,Z1821,Z1821⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7054,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z372,(R (R Z4913 u39 39) u103 103),Z372,Z372⟩,⟨Z1204,Z5419,Z1204,Z1204⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z6306 u16 16) u80 80) u92 92),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3503,(R (R Z7402 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z532,Z5023,Z532,Z532⟩,⟨Z1381,Z5587,Z1381,Z1381⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z6504 u92 92),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,⟨Z3823,Z7522,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4483 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R Z5207 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5818 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2783 u120 120),Z6820,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z282,Z4806,Z282,Z282⟩,⟨Z1122,(R Z5329 u84 84),Z1122,Z1122⟩,⟨Z1857,(R (R Z6112 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7107 u92 92),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4939 u84 84),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1220 56),Z5453,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u108 Z2164 108),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3566,(R (R Z7425 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z558,(R Z5057 u84 84),Z558,Z558⟩,⟨Z1421,(R (R Z5630 u39 39) u103 103),Z1421,Z1421⟩,⟨(R u113 Z2510 113),(R Z6558 u122 122),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3861,(R Z7633 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4623 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z985 u84 84),Z5238,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5868,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2843 56),(R Z6850 u116 116),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z298,Z4840,Z298,Z298⟩,⟨Z1146,(R Z5356 u84 84),Z1146,Z1146⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨Z3352,(R Z7216 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z472,Z4965,Z472,Z472⟩,⟨(R u93 Z1286 93),Z5494,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2277 108),Z6410,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3633,(R (R Z7445 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5088,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2528 49),Z6614,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3991,(R Z7673 u116 116),Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4223 u39 39) u103 103),Z7772,(R u65 Z24 65)⟩,⟨Z724,(R (R Z5149 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1508 29),Z5732,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2614 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z178,Z4750,Z178,Z178⟩,⟨Z1007,Z5279,Z1007,Z1007⟩,⟨Z1762,Z6012,Z1762,Z1762⟩,⟨(R Z2968 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4878 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1184,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1184,Z1184⟩,⟨Z2045,Z6260,Z2045,Z2045⟩,⟨Z3454,(R Z7341 u123 123),Z3454,Z3454⟩⟩,⟨⟨Z507,Z5002,Z507,Z507⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5551 u39 39) u103 103),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2357 109),(R Z6470 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3762,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4296 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z5181,Z894,Z894⟩,⟨(R u29 Z1556 29),(R (R Z5790 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u56 Z2750 56),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z244,(R Z4789 u84 84),Z244,Z244⟩,⟨Z1091,(R Z5313 u84 84),Z1091,Z1091⟩,⟨Z1828,Z6068,Z1828,Z1828⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7070 u16 16) u80 80),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4921 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1208 56),Z5430,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z2110 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3517,(R (R Z7407 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z542,(R (R Z5029 u39 39) u103 103),Z542,Z542⟩,⟨Z1403,Z5597,Z1403,Z1403⟩,⟨Z2435,(R Z6520 u92 92),Z2435,Z2435⟩,⟨Z3830,(R (R Z7554 u116 116) u122 122),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4523 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,Z5215,Z941,Z941⟩,⟨Z1606,(R (R Z5826 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2787,(R Z6829 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z286,Z4813,Z286,Z286⟩,⟨Z1131,(R Z5335 u84 84),Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z6130,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z3317,(R (R Z7188 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4944 u39 39) u84 84) u103 103),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1235,Z5468,Z1235,Z1235⟩,⟨(R Z2187 u122 122),(R Z6358 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3585,(R (R Z7430 u16 16) u80 80),Z3585,Z3585⟩⟩,⟨⟨Z562,Z5071,Z562,Z562⟩,⟨Z1430,Z5642,Z1430,Z1430⟩,⟨(R u113 Z2514 113),Z6572,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3874,(R Z7638 u92 92),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4631 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,Z5245,Z991,Z991⟩,⟨Z1712,Z5968,Z1712,Z1712⟩,⟨(R u56 Z2850 56),Z6859,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z314,Z4849,Z314,Z314⟩,⟨Z1155,(R Z5364 u84 84),Z1155,Z1155⟩,⟨Z1961,Z6200,Z1961,Z1961⟩,⟨Z3373,Z7268,Z3373,Z3373⟩⟩,⟨⟨Z483,(R (R Z4971 u39 39) u103 103),Z483,Z483⟩,⟨Z1304,Z5508,Z1304,Z1304⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6418,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3641,(R (R (R Z7451 u16 16) u80 80) u123 123),Z3641,Z3641⟩⟩,⟨⟨(R u108 Z606 108),Z5100,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1492 93),Z5687,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2532 49),(R Z6656 u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z4032,(R (R Z7691 u92 92) u116 116),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4254 u84 84),(R Z7803 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z5157 u39 39) u103 103),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1528 93),Z5745,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2682 49),Z6771,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z189,Z4767,Z189,Z189⟩,⟨Z1014,(R (R Z5286 u39 39) u103 103),Z1014,Z1014⟩,⟨Z1789,(R Z6024 u123 123),Z1789,Z1789⟩,⟨Z3018,(R Z6948 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z356,Z4888,Z356,Z356⟩,⟨Z1193,(R Z5401 u84 84),Z1193,Z1193⟩,⟨(R u56 Z2049 56),(R Z6272 u116 116),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3460,(R Z7356 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z511,Z5006,Z511,Z511⟩,⟨(R (R Z1359 u92 92) u122 122),(R (R Z5561 u39 39) u103 103),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2361 109),Z6480,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3767,Z7496,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4352,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R Z5193 u84 84),Z907,Z907⟩,⟨(R u29 Z1567 29),Z5796,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2769,Z6801,Z2769,Z2769⟩⟩,⟨⟨Z262,(R Z4794 u84 84),Z262,Z262⟩,⟨Z1108,(R Z5318 u84 84),Z1108,Z1108⟩,⟨Z1837,Z6086,Z1837,Z1837⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7077 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z385,Z4926,Z385,Z385⟩,⟨Z1212,Z5438,Z1212,Z1212⟩,⟨(R u109 Z2122 109),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3528,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3528,Z3528⟩⟩,⟨⟨Z546,(R (R Z5035 u39 39) u103 103),Z546,Z546⟩,⟨(R (R Z1410 u92 92) u123 123),Z5610,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u49 Z2490 49),Z6536,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3848,(R Z7576 u123 123),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4560 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z958,Z5221,Z958,Z958⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5837 u39 39) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2828,(R Z6834 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z290,(R (R Z4818 u39 39) u103 103),Z290,Z290⟩,⟨Z1136,(R Z5343 u84 84),Z1136,Z1136⟩,⟨Z1924,Z6140,Z1924,Z1924⟩,⟨Z3325,(R (R Z7192 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),(R Z4951 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1251 u120 120),Z5476,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2219 108),Z6368,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3613,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3613,Z3613⟩⟩,⟨⟨Z567,(R Z5077 u84 84),Z567,Z567⟩,⟨(R u29 Z1470 29),Z5658,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),Z6586,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3878,Z7643,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4648 u39 39) u103 103),Z158,Z158⟩,⟨Z995,Z5253,Z995,Z995⟩,⟨Z1737,Z5980,Z1737,Z1737⟩,⟨(R u56 Z2859 56),(R (R Z6872 u116 116) u123 123),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z323 u39 39),Z4857,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,(R Z5373 u84 84),Z1167,Z1167⟩,⟨Z1967,(R Z6212 u116 116),Z1967,Z1967⟩,⟨Z3393,(R (R Z7295 u16 16) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z492,Z4978,Z492,Z492⟩,⟨Z1317,Z5519,Z1317,Z1317⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6432,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3649,(R (R (R Z7458 u16 16) u80 80) u122 122),Z3649,Z3649⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5110,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5697,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R Z6666 u116 116) u123 123),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,⟨(R (R Z4091 u39 39) u103 103),(R (R Z7718 u92 92) u116 116),(R (R Z4091 u39 39) u103 103),(R (R Z4091 u39 39) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4134,(R Z7739 u123 123),(R u1 Z14 1)⟩,⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5129,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1501 29),(R (R Z5717 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2579 49),(R Z6692 u122 122),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z163,Z4734,Z163,Z163⟩,⟨Z1000,Z5263,Z1000,Z1000⟩,⟨Z1754,Z5992,Z1754,Z1754⟩,⟨(R u49 Z2895 49),(R Z6911 u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z334,Z4867,Z334,Z334⟩,⟨Z1173,(R Z5381 u84 84),Z1173,Z1173⟩,⟨Z1973,(R (R Z6234 u16 16) u80 80),Z1973,Z1973⟩,⟨Z3420,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3420,Z3420⟩⟩,⟨⟨Z499,Z4985,Z499,Z499⟩,⟨Z1328,Z5532,Z1328,Z1328⟩,⟨(R u109 Z2317 109),(R Z6452 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3689,(R (R (R Z7465 u16 16) u80 80) u122 122),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R Z4276 u84 84),Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5165 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2720 113),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4779,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1057 29),Z5297,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),(R (R Z6042 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z3024 u60 60),(R Z6960 u92 92),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z365,Z4907,Z365,Z365⟩,⟨Z1201,(R Z5411 u84 84),Z1201,Z1201⟩,⟨Z2074,(R (R Z6300 u16 16) u80 80),Z2074,Z2074⟩,⟨Z3496,(R (R Z7399 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z522,Z5014,Z522,Z522⟩,⟨Z1374,Z5572,Z1374,Z1374⟩,⟨Z2381,(R Z6498 u92 92),Z2381,Z2381⟩,⟨Z3794,(R Z7513 u92 92),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4447,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,(R Z5202 u84 84),Z929,Z929⟩,⟨(R u93 Z1583 93),Z5810,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2780,Z6813,Z2780,Z2780⟩⟩,⟨⟨Z276,Z4803,Z276,Z276⟩,⟨Z1118,(R Z5325 u84 84),Z1118,Z1118⟩,⟨Z1851,Z6102,Z1851,Z1851⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7085,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z395,Z4936,Z395,Z395⟩,⟨(R u56 Z1217 56),Z5448,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R (R Z2158 u41 41) u44 44) u46 46),(R (R Z6336 u16 16) u80 80),(R (R (R Z2158 u41 41) u44 44) u46 46),(R (R (R Z2158 u41 41) u44 44) u46 46)⟩,⟨Z3536,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3536,Z3536⟩⟩,⟨⟨Z555,Z5049,Z555,Z555⟩,⟨Z1416,(R (R Z5625 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u113 Z2507 113),Z6552,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3855,(R Z7618 u116 116),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4599,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,Z5230,Z980,Z980⟩,⟨(R (R Z1653 u80 80) u92 92),Z5855,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6844,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z295,Z4837,Z295,Z295⟩,⟨Z1143,(R Z5352 u84 84),Z1143,Z1143⟩,⟨(R (R Z1945 u37 37) u46 46),(R (R Z6174 u16 16) u80 80),(R (R Z1945 u37 37) u46 46),(R (R Z1945 u37 37) u46 46)⟩,⟨Z3337,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3337,Z3337⟩⟩,⟨⟨Z459,Z4959,Z459,Z459⟩,⟨(R u29 Z1266 29),(R (R Z5487 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6402,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3618,(R (R (R (R Z7441 u16 16) u80 80) u92 92) u122 122),Z3618,Z3618⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z5083 u84 84),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5675,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),(R Z6606 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3986 u84 84),Z7663,(R Z3986 u84 84),(R Z3986 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4159 u39 39) u103 103),(R Z7755 u116 116),(R u65 Z20 65)⟩,⟨(R Z720 u80 80),(R (R Z5140 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2590 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z167,(R (R Z4743 u39 39) u103 103),Z167,Z167⟩,⟨Z1004,Z5276,Z1004,Z1004⟩,⟨Z1759,Z6000,Z1759,Z1759⟩,⟨Z2963,(R (R Z6936 u16 16) u80 80),Z2963,Z2963⟩⟩,⟨⟨(R Z348 u103 103),Z4875,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1179,(R Z5388 u84 84),Z1179,Z1179⟩,⟨Z2030,Z6254,Z2030,Z2030⟩,⟨Z3434,Z7311,Z3434,Z3434⟩⟩,⟨⟨Z504,(R (R Z4994 u39 39) u103 103),Z504,Z504⟩,⟨Z1341,Z5541,Z1341,Z1341⟩,⟨(R u109 Z2325 109),Z6460,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3758,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4284 u39 39) u84 84) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5171 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,Z5773,Z1552,Z1552⟩,⟨(R u56 Z2745 56),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4785 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z5305,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z6056,Z1822,Z1822⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7056,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z374 u16 16),Z4916,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 Z1205 56),Z5420,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3505,(R (R Z7403 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z536,Z5024,Z536,Z536⟩,⟨Z1382,(R (R Z5590 u39 39) u103 103),Z1382,Z1382⟩,⟨(R u47 (R u45 Z2394 45) 47),(R (R Z6510 u92 92) u116 116),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,⟨Z3826,(R Z7525 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4494,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),Z5209,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z5821 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2784 u120 120),Z6821,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z283,Z4808,Z283,Z283⟩,⟨Z1125,(R Z5330 u84 84),Z1125,Z1125⟩,⟨(R u108 Z1859 108),Z6114,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u128 Z3306 128),(R Z7112 u116 116),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z402,(R Z4940 u84 84),Z402,Z402⟩,⟨(R u56 Z1221 56),(R (R Z5456 u39 39) u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2171,Z6350,Z2171,Z2171⟩,⟨Z3572,(R (R Z7426 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z559,Z5060,Z559,Z559⟩,⟨Z1424,(R (R Z5631 u39 39) u103 103),Z1424,Z1424⟩,⟨(R u113 Z2511 113),(R Z6560 u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3866,(R Z7634 u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4624 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z986 u84 84),(R (R Z5239 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5954,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2844 56),Z6852,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z299,(R (R Z4841 u39 39) u103 103),Z299,Z299⟩,⟨Z1147,(R Z5358 u84 84),Z1147,Z1147⟩,⟨Z1956,(R Z6192 u92 92),Z1956,Z1956⟩,⟨Z3357,(R Z7227 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z475,Z4966,Z475,Z475⟩,⟨(R u93 Z1287 93),Z5498,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6412,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3635,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z593,Z5093,Z593,Z593⟩,⟨(R u93 Z1489 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2529 49),Z6616,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z4003,(R Z7674 u116 116),Z4003,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4224 u39 39) u103 103),(R Z7774 u123 123),(R u65 Z25 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z5150,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5733,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),(R Z6761 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z180,(R Z4752 u84 84),Z180,Z180⟩,⟨Z1008,Z5280,Z1008,Z1008⟩,⟨Z1763,Z6014,Z1763,Z1763⟩,⟨(R Z2969 u60 60),(R (R Z6942 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4881 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1186,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1186,Z1186⟩,⟨(R u56 Z2046 56),Z6262,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3455,(R Z7348 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z508,Z5003,Z508,Z508⟩,⟨(R (R Z1356 u92 92) u122 122),Z5554,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2358 109),(R Z6472 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3763,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z896,Z5182,Z896,Z896⟩,⟨(R u29 Z1557 29),(R (R Z5791 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2752,Z6793,Z2752,Z2752⟩⟩,⟨⟨Z247,(R Z4790 u84 84),Z247,Z247⟩,⟨Z1095,(R Z5314 u84 84),Z1095,Z1095⟩,⟨Z1830,Z6070,Z1830,Z1830⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z7071 u16 16) u80 80) u92 92),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z380,Z4922,Z380,Z380⟩,⟨Z1209,Z5434,Z1209,Z1209⟩,⟨(R u109 Z2115 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3521,(R (R (R Z7408 u16 16) u80 80) u122 122),Z3521,Z3521⟩⟩,⟨⟨Z543,(R (R Z5030 u39 39) u103 103),Z543,Z543⟩,⟨(R Z1407 u92 92),(R (R Z5600 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6524 u92 92) u122 122),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3842,(R Z7567 u92 92),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4524 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z953,Z5216,Z953,Z953⟩,⟨(R Z1627 u16 16),(R (R Z5827 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u56 Z2791 56),(R Z6830 u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z287,Z4814,Z287,Z287⟩,⟨Z1132,(R Z5340 u84 84),Z1132,Z1132⟩,⟨(R u109 Z1906 109),Z6134,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3318,(R (R Z7189 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z406,(R Z4945 u84 84),Z406,Z406⟩,⟨Z1241,(R (R Z5473 u39 39) u103 103),Z1241,Z1241⟩,⟨Z2189,(R Z6360 u92 92),Z2189,Z2189⟩,⟨Z3589,(R (R (R Z7431 u16 16) u80 80) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z563,Z5072,Z563,Z563⟩,⟨(R Z1435 u60 60),Z5645,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u113 Z2515 113),(R Z6578 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3875,(R Z7639 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4632 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z992,Z5246,Z992,Z992⟩,⟨Z1723,(R (R Z5970 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u56 Z2852 56),(R Z6861 u123 123),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z317,(R (R Z4851 u39 39) u103 103),Z317,Z317⟩,⟨Z1158,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1158,Z1158⟩,⟨Z1962,Z6202,Z1962,Z1962⟩,⟨Z3375,(R (R Z7280 u116 116) u122 122),Z3375,Z3375⟩⟩,⟨⟨Z486,Z4972,Z486,Z486⟩,⟨Z1307,Z5509,Z1307,Z1307⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6420,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3642,(R (R Z7453 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5101,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1493 93),Z5688,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2554 113),(R Z6658 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z4052,(R Z7697 u92 92),Z4052,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4256 u84 84),(R Z7804 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z5159,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1529 93),Z5746,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2708 113),(R Z6773 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4769,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1015,(R (R Z5287 u39 39) u103 103),Z1015,Z1015⟩,⟨(R Z1812 u103 103),Z6030,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z3019,Z6949,Z3019,Z3019⟩⟩,⟨⟨Z357,Z4896,Z357,Z357⟩,⟨Z1195,(R Z5403 u84 84),Z1195,Z1195⟩,⟨(R u56 Z2050 56),Z6280,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3488,Z7362,Z3488,Z3488⟩⟩,⟨⟨Z512,Z5007,Z512,Z512⟩,⟨Z1360,(R (R Z5564 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2362 109),(R Z6484 u122 122),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3769,(R Z7501 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4386,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5195 u84 84),Z908,Z908⟩,⟨(R u29 Z1568 29),Z5797,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2770,Z6806,Z2770,Z2770⟩⟩,⟨⟨Z263,(R Z4797 u84 84),Z263,Z263⟩,⟨Z1111,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1111,Z1111⟩,⟨Z1845,Z6088,Z1845,Z1845⟩,⟨(R u128 Z3246 128),(R (R Z7078 u16 16) u80 80),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z386,Z4928,Z386,Z386⟩,⟨Z1213,Z5441,Z1213,Z1213⟩,⟨Z2133,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2133,Z2133⟩,⟨Z3530,(R (R Z7413 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z548,Z5037,Z548,Z548⟩,⟨(R (R Z1411 u92 92) u123 123),Z5612,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u49 Z2492 49),Z6538,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3849,(R Z7578 u92 92),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4584,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z959,Z5223,Z959,Z959⟩,⟨(R (R Z1631 u16 16) u64 64),Z5838,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2831,(R (R Z6837 u92 92) u123 123),Z2831,Z2831⟩⟩,⟨⟨Z291,Z4825,Z291,Z291⟩,⟨Z1137,(R Z5345 u84 84),Z1137,Z1137⟩,⟨Z1936,(R Z6146 u116 116),Z1936,Z1936⟩,⟨Z3326,(R (R Z7193 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z441 65),Z4952,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R Z5481 u39 39) u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u108 Z2224 108),(R Z6378 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3614,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z568,(R Z5078 u84 84),Z568,Z568⟩,⟨(R u29 Z1474 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2521 113),Z6588,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3879,(R Z7646 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z159,Z4651,Z159,Z159⟩,⟨Z996,Z5256,Z996,Z996⟩,⟨Z1749,Z5984,Z1749,Z1749⟩,⟨(R (R u56 Z2862 56) u64 64),Z6874,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z328,Z4858,Z328,Z328⟩,⟨Z1169,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1169,Z1169⟩,⟨Z1968,Z6216,Z1968,Z1968⟩,⟨Z3395,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3395,Z3395⟩⟩,⟨⟨Z495,Z4979,Z495,Z495⟩,⟨Z1321,(R (R Z5524 u39 39) u103 103),Z1321,Z1321⟩,⟨(R u108 Z2290 108),Z6434,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3651,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3651,Z3651⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5113,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5700,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2575,(R (R Z6668 u116 116) u123 123),Z2575,Z2575⟩,⟨Z4104,(R (R (R Z7720 u92 92) u116 116) u122 122),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4144,(R Z7742 u116 116),(R u1 Z16 1)⟩,⟨Z715,(R (R Z5130 u39 39) u103 103),Z715,Z715⟩,⟨(R u29 Z1502 29),Z5720,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2587 49),(R Z6696 u123 123),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z164,(R Z4735 u84 84),Z164,Z164⟩,⟨Z1001,Z5267,Z1001,Z1001⟩,⟨Z1755,Z5994,Z1755,Z1755⟩,⟨(R u113 Z2939 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z340,(R (R Z4868 u39 39) u103 103),Z340,Z340⟩,⟨Z1175,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1175,Z1175⟩,⟨Z1974,(R (R Z6236 u16 16) u80 80),Z1974,Z1974⟩,⟨Z3422,(R (R Z7303 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z501,Z4986,Z501,Z501⟩,⟨Z1330,Z5533,Z1330,Z1330⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3708,(R (R (R Z7466 u16 16) u80 80) u123 123),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4278 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5166 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2731,(R (R Z6783 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z4782,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,Z5298,Z1065,Z1065⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7011,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z366,Z4910,Z366,Z366⟩,⟨Z1202,(R Z5417 u84 84),Z1202,Z1202⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6302 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3498,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3498,Z3498⟩⟩,⟨⟨Z525,Z5016,Z525,Z525⟩,⟨Z1375,Z5579,Z1375,Z1375⟩,⟨(R u47 (R u45 Z2383 45) 47),(R Z6500 u92 92),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,⟨Z3797,(R (R Z7516 u92 92) u116 116),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R Z5203 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1590 93),Z5816,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2781 u120 120),(R Z6818 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z277,Z4804,Z277,Z277⟩,⟨Z1119,(R Z5327 u84 84),Z1119,Z1119⟩,⟨(R u108 Z1853 108),Z6106,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7086,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z398,(R Z4937 u84 84),Z398,Z398⟩,⟨Z1218,Z5449,Z1218,Z1218⟩,⟨(R (R (R Z2159 u41 41) u44 44) u46 46),(R (R (R Z6340 u16 16) u80 80) u122 122),(R (R (R Z2159 u41 41) u44 44) u46 46),(R (R (R Z2159 u41 41) u44 44) u46 46)⟩,⟨Z3538,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3538,Z3538⟩⟩,⟨⟨Z556,Z5050,Z556,Z556⟩,⟨Z1418,(R (R Z5626 u39 39) u103 103),Z1418,Z1418⟩,⟨(R u113 Z2508 113),Z6554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3856,(R (R Z7620 u116 116) u122 122),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4602,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z983 u84 84),Z5233,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5856,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6846 u123 123),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z296,Z4838,Z296,Z296⟩,⟨Z1144,(R Z5353 u84 84),Z1144,Z1144⟩,⟨(R (R Z1948 u37 37) u46 46),(R (R Z6176 u16 16) u80 80),(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,⟨Z3339,(R Z7204 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z465,Z4961,Z465,Z465⟩,⟨(R u29 Z1267 29),Z5488,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6404,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3619,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z3619,Z3619⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5086 u84 84),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5678,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),(R Z6608 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3988 u84 84),(R Z7664 u122 122),(R Z3988 u84 84),(R Z3988 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4184,(R (R Z7757 u116 116) u123 123),(R u65 Z21 65)⟩,⟨(R Z721 u80 80),Z5143,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2591 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z172,Z4746,Z172,Z172⟩,⟨Z1005,(R (R Z5277 u39 39) u103 103),Z1005,Z1005⟩,⟨Z1760,(R Z6006 u116 116),Z1760,Z1760⟩,⟨Z2964,(R (R Z6938 u16 16) u80 80),Z2964,Z2964⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4876 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1180,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1180,Z1180⟩,⟨(R u56 Z2042 56),Z6256,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3451,Z7320,Z3451,Z3451⟩⟩,⟨⟨Z505,Z4997,Z505,Z505⟩,⟨Z1350,(R (R Z5543 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z6462,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3759,(R (R Z7479 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4288 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5173,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5788,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u56 Z2748 56),(R (R Z6788 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4787 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),Z5306,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z6062,Z1824,Z1824⟩,⟨Z3158,(R (R Z7068 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z377 u16 16),Z4919,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1206,(R (R Z5423 u39 39) u103 103),Z1206,Z1206⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z6310 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3506,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z539,Z5027,Z539,Z539⟩,⟨Z1383,Z5593,Z1383,Z1383⟩,⟨(R u47 (R u45 Z2395 45) 47),(R (R Z6512 u92 92) u116 116),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,⟨Z3827,(R Z7533 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z87,Z4496,Z87,Z87⟩,⟨Z934,Z5213,Z934,Z934⟩,⟨(R u93 Z1594 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2785,(R Z6823 u116 116),Z2785,Z2785⟩⟩,⟨⟨Z284,Z4811,Z284,Z284⟩,⟨Z1127,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1127,Z1127⟩,⟨(R u108 Z1862 108),Z6118,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7114,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4941 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1229,Z5459,Z1229,Z1229⟩,⟨(R u108 Z2173 108),Z6354,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3581,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3581,Z3581⟩⟩,⟨⟨Z560,(R (R Z5065 u39 39) u103 103),Z560,Z560⟩,⟨Z1425,Z5633,Z1425,Z1425⟩,⟨(R u113 Z2512 113),(R Z6564 u123 123),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3868,(R Z7635 u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4627 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,Z5241,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5956,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2846 56),(R Z6857 u116 116),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z300,Z4844,Z300,Z300⟩,⟨Z1148,(R Z5361 u84 84),Z1148,Z1148⟩,⟨Z1957,Z6194,Z1957,Z1957⟩,⟨Z3359,(R (R Z7242 u92 92) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z476,Z4967,Z476,Z476⟩,⟨(R u93 Z1292 93),Z5501,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2279 108),Z6414,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3637,(R (R Z7448 u16 16) u80 80),Z3637,Z3637⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5094 u39 39) u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1490 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2530 49),(R Z6620 u122 122),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z4020 u39 39) u103 103),Z7678,(R (R Z4020 u39 39) u103 103),(R (R Z4020 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4231,(R Z7783 u116 116),(R u65 Z26 65)⟩,⟨Z767,Z5152,Z767,Z767⟩,⟨(R u29 Z1510 29),Z5738,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u56 Z2647 56),(R Z6768 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z185,Z4759,Z185,Z185⟩,⟨Z1009,Z5283,Z1009,Z1009⟩,⟨Z1765,Z6016,Z1765,Z1765⟩,⟨(R Z2970 u60 60),(R (R (R Z6944 u16 16) u80 80) u123 123),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z353,(R (R Z4882 u39 39) u103 103),Z353,Z353⟩,⟨Z1187,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1187,Z1187⟩,⟨(R u56 Z2047 56),Z6264,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3456,Z7353,Z3456,Z3456⟩⟩,⟨⟨Z509,(R (R Z5004 u39 39) u103 103),Z509,Z509⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5559 u39 39) u103 103),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2359 109),Z6476,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3764,(R Z7490 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4339 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z905,Z5185,Z905,Z905⟩,⟨(R u29 Z1564 29),(R (R Z5794 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2754,(R Z6795 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z249,(R (R (R Z4791 u39 39) u84 84) u103 103),Z249,Z249⟩,⟨Z1101,(R Z5316 u84 84),Z1101,Z1101⟩,⟨Z1831,(R Z6078 u116 116),Z1831,Z1831⟩,⟨(R Z3209 u122 122),(R (R Z7074 u16 16) u80 80),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z382,Z4923,Z382,Z382⟩,⟨(R u56 Z1210 56),(R (R Z5435 u39 39) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2116 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3524,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3524,Z3524⟩⟩,⟨⟨Z544,(R (R Z5031 u39 39) u103 103),Z544,Z544⟩,⟨(R (R Z1408 u92 92) u123 123),Z5603,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z6528 u92 92) u123 123),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,⟨Z3843,Z7570,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z954,Z5217,Z954,Z954⟩,⟨(R Z1628 u64 64),(R (R Z5830 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u56 Z2794 56),(R Z6831 u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z288,Z4815,Z288,Z288⟩,⟨Z1133,(R Z5341 u84 84),Z1133,Z1133⟩,⟨(R u109 Z1917 109),Z6136,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3319,(R (R Z7190 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z408 1),(R Z4947 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5474,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨Z3591,(R (R (R Z7432 u16 16) u80 80) u123 123),Z3591,Z3591⟩⟩,⟨⟨Z564,(R Z5074 u84 84),Z564,Z564⟩,⟨(R Z1437 u60 60),Z5646,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2516 113),(R Z6580 u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3876,(R (R Z7640 u92 92) u122 122),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4643 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,(R (R Z5250 u39 39) u103 103),Z993,Z993⟩,⟨Z1735,(R (R Z5972 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u56 Z2853 56),(R Z6869 u116 116),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z321,Z4852,Z321,Z321⟩,⟨Z1160,(R Z5368 u84 84),Z1160,Z1160⟩,⟨Z1963,Z6204,Z1963,Z1963⟩,⟨Z3382,(R (R Z7293 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z488,Z4974,Z488,Z488⟩,⟨Z1309,(R (R Z5513 u39 39) u103 103),Z1309,Z1309⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6426 u116 116),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3644,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5103,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5691,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2555 113),(R Z6660 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z4060 u84 84),(R (R Z7699 u92 92) u116 116),(R Z4060 u84 84),(R Z4060 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4258 u84 84),(R (R Z7806 u116 116) u123 123),(R u65 Z31 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z5160,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1530 93),Z5752,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2713 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4771,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1042,(R (R Z5290 u39 39) u103 103),Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z6034,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z3020 u60 60),Z6950,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z359,Z4897,Z359,Z359⟩,⟨Z1196,(R Z5406 u84 84),Z1196,Z1196⟩,⟨(R Z2052 u39 39),(R (R Z6294 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3489,(R Z7364 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z513,Z5010,Z513,Z513⟩,⟨Z1368,(R (R Z5565 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2363 109),(R Z6486 u123 123),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3773,Z7507,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4391 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R Z5198 u84 84),Z926,Z926⟩,⟨(R u93 Z1580 93),Z5801,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2777,(R Z6807 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z267,(R Z4798 u84 84),Z267,Z267⟩,⟨Z1114,(R Z5320 u84 84),Z1114,Z1114⟩,⟨(R u108 Z1846 108),(R Z6090 u122 122),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z3263 u111 111) u123 123),(R (R (R Z7080 u16 16) u80 80) u123 123),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z389,(R (R Z4929 u39 39) u103 103),Z389,Z389⟩,⟨(R u56 Z1214 56),Z5442,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2136,(R (R Z6330 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3531,(R (R Z7415 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z550,Z5040,Z550,Z550⟩,⟨(R Z1412 u123 123),Z5616,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u49 Z2496 49),Z6540,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3850,(R (R Z7582 u92 92) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4591 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z960,Z5226,Z960,Z960⟩,⟨(R (R Z1632 u16 16) u64 64),Z5841,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6839,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z292,Z4827,Z292,Z292⟩,⟨Z1139,(R Z5347 u84 84),Z1139,Z1139⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z3327,(R (R Z7194 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z446 65),Z4955,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5482 u39 39) u103 103),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6386,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3615,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z573,(R Z5079 u84 84),Z573,Z573⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,(R Z6592 u122 122),Z2522,Z2522⟩,⟨Z3880,(R Z7654 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z160,Z4656,Z160,Z160⟩,⟨Z997,Z5257,Z997,Z997⟩,⟨Z1750,(R Z5986 u92 92),Z1750,Z1750⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6886 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z329,Z4859,Z329,Z329⟩,⟨Z1170,(R Z5375 u84 84),Z1170,Z1170⟩,⟨Z1969,Z6218,Z1969,Z1969⟩,⟨Z3397,(R (R Z7297 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z496,Z4980,Z496,Z496⟩,⟨Z1322,Z5526,Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z6436,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3675,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R u93 Z1498 93),Z5701,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z4116,Z7733,Z4116,Z4116⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29751 ok29751)
