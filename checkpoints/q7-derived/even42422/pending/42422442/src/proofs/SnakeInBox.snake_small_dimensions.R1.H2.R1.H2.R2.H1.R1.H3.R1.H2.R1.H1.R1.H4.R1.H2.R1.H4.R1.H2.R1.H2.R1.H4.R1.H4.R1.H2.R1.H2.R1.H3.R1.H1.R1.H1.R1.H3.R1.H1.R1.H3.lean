import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2056315) (lf 16845930564) (lf 57349)) (node (lf 8412526040113556504708) (lf 983075) (lf 129755660517446) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 11274928168) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 8265096202707324796972) (lf 8523604047) (lf 8523604047))) (node (node (lf 13356032135) (lf 3440927) (lf 6125057697579801018376) (lf 13356032135)) (node (lf 59927477723173) (lf 107214061666350) (lf 8707836089169320017990) (lf 59927477723173)) (node (lf 114912724082885) (lf 12885884992) (lf 114912724082885) (lf 114912724082885)) (node (lf 9003074085041038983332) (lf 100063611830326) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 96217938911367) (lf 3244369) (lf 9002839847275296391180) (lf 96217938911367)) (node (lf 134702859493557) (lf 116561319788628) (lf 134702859493557) (lf 134702859493557)) (node (lf 102158438002440724053245970) (lf 6715398556030482104350) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016824881924623630630988) (lf 1008918474770874444) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118208171532423) (lf 3391869) (lf 7969930271034297679894) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 7084360451406527102992) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571222) (lf 783718702461075496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 1130494775330652172) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1130537659237564472) (lf 1335431)) (node (lf 127005875298439) (lf 878300893987373086) (lf 135255500439656) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 123156845821996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321425) (lf 9371765740242601426990) (lf 15101321425) (lf 15101321425))) (node (node (lf 79174032212100) (lf 3375405) (lf 129751499767816) (lf 79174032212100)) (node (lf 1062952877763674252) (lf 107214598160438) (lf 8707908156658962727000) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 131955086458956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577847527) (lf 954868679756595264) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225023080250851336) (lf 3440993) (lf 127552879132686) (lf 1225023080250851336)) (node (lf 30239992635415) (lf 94567664025616) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530437) (lf 8264961087021922041886) (lf 119311307530437) (lf 119311307530437)) (node (lf 1957999) (lf 8322482254) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 878296495001272336) (lf 118758262374436) (lf 1302559)) (node (lf 8389107765) (lf 954842291477479440) (lf 8389107765) (lf 8389107765)) (node (lf 12691900403601495457864) (lf 7822284270745919422504) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434528969722038816768052) (lf 1130485979774369812) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4630683653) (lf 16107962560) (lf 1130538759688732742) (lf 4630683653)) (node (lf 57728185999369) (lf 1144021518340046878) (lf 9002947957855609290808) (lf 57728185999369)) (node (lf 57730333745223) (lf 11677958190) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 8265105211006091182126) (lf 1876131) (lf 1876131))) (node (node (lf 42332338626565) (lf 3359035) (lf 7674737322161552801800) (lf 42332338626565)) (node (lf 855780147877691534) (lf 5235081283) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843434573) (lf 139652204838996) (lf 62127843434573) (lf 62127843434573)) (node (lf 108807751488355205487820872) (lf 112158239719496) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5570224147) (lf 3195245) (lf 8781587005880947834894) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 6346391609265000529936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9002984002601856041108) (lf 1008893184392675358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788374758) (lf 1008923972597448790) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 15100797073) (lf 11677319203) (lf 127554489745446) (lf 15100797073)) (node (lf 4228243487) (lf 1008885489422041104) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 92367298871336) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 16845553686) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 1130537662727225452) (lf 4764803079)) (node (lf 1044936279962468488) (lf 94568939372588) (lf 7969930296323065118788) (lf 1044936279962468488)) (node (lf 7181295691) (lf 112162400469046) (lf 7181295691) (lf 7181295691)) (node (lf 7852630117) (lf 8265096207105371308084) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 3162439) (lf 9003074032256896827400) (lf 112711552835717)) (node (lf 1482805) (lf 1008918479804039244) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 6346436652957855711262) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906726091) (lf 131949449314376) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 3342709) (lf 7305658333195195957270) (lf 14295408773)) (node (lf 106115288719541) (lf 756683907470262288) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415315) (lf 1008893186271871006) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194349) (lf 1130485978969063432) (lf 16175194349) (lf 16175194349))) (node (node (lf 29140078370853) (lf 639011) (lf 127555697705016) (lf 29140078370853)) (node (lf 175926223028284) (lf 112160789856286) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369941) (lf 864785691690139692) (lf 8389369941) (lf 8389369941)) (node (lf 1112522164304265398) (lf 1130534359360454692) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 155655) (lf 2056435) (lf 16846225512) (lf 155655)) (node (lf 88859811084653856798556166) (lf 1015843) (lf 118761215164496) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 11275272232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114603743) (lf 963864886579478572) (lf 17114603743) (lf 17114603743))) (node (node (lf 40133315338247) (lf 3195173) (lf 8707601867903835865096) (lf 40133315338247)) (node (lf 11068532857727317475340) (lf 918841538447507508) (lf 8781695123058330501190) (lf 11068532857727317475340)) (node (lf 112713566560397) (lf 639048) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274567) (lf 963870383869182006) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206245908618) (lf 3359063) (lf 8707800028486463782924) (lf 783713206245908618)) (node (lf 103915996881045) (lf 123153356161091) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309215443) (lf 8855220868584682405918) (lf 16309215443) (lf 16309215443)) (node (lf 132507057873069) (lf 1008922871206674510) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 963857191810515078) (lf 3506557) (lf 8560262110191096102934) (lf 963857191810515078)) (node (lf 2056381) (lf 810727106085814288) (lf 2056381) (lf 2056381)) (node (lf 1777753) (lf 7527082322370501181480) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1130517865075179532) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 17114718431) (lf 1130522266879852612) (lf 1597579)) (node (lf 8486322021408760414342) (lf 107212987498526) (lf 7305793459875714990136) (lf 8486322021408760414342)) (node (lf 126458200121538) (lf 139649520484396) (lf 126458200121538) (lf 126458200121538)) (node (lf 15101272273) (lf 95662746697774) (lf 15101272273) (lf 15101272273))) (node (node (lf 92368641532036) (lf 3359023) (lf 7231952413996934955016) (lf 92368641532036)) (node (lf 25841409253391) (lf 1080963977066709046) (lf 8781713147352444665944) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 14227767374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781927) (lf 105561438404672) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059469) (lf 3539297) (lf 135249460641806) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 105562780467216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 7822284265248361283614) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438324303) (lf 963886876543598676) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10551960982613777399822) (lf 107212048023568) (lf 134151425392676) (lf 10551960982613777399822)) (node (lf 1581245) (lf 79173159288848) (lf 1581245) (lf 1581245)) (node (lf 14564376788) (lf 92364211814440) (lf 14564376788) (lf 14564376788)) (node (lf 134706416615604) (lf 1130504671472320532) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 1130537660848177232) (lf 11074084997)) (node (lf 128104447402149) (lf 107213658587176) (lf 9002983986652628320312) (lf 128104447402149)) (node (lf 57729796874309) (lf 12080185396) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 1008901982096457774) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3350935) (lf 9002902895471056437256) (lf 112709673787531)) (node (lf 1071961176664227982) (lf 117660831105096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523123217) (lf 14362312790) (lf 44535523123217) (lf 44535523123217)) (node (lf 108807751488355205487591464) (lf 123151745400904) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161207443) (lf 3244399) (lf 8781623034677966864398) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 711647910793822224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 1144001175227056158) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788341934) (lf 117656066654294) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1843393) (lf 12080144436) (lf 9002839861568947552294) (lf 1843393)) (node (lf 12953575599) (lf 1080943083728535568) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 963862687287787560) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519593014) (lf 1130517865746268182) (lf 113039213253971786519593014) (lf 113039213253971786519593014)))) (node (node (node (lf 2617434119) (lf 3375377) (lf 76974940848136) (lf 2617434119)) (node (lf 7181033515) (lf 1080971124496269356) (lf 8560262135479863541828) (lf 7181033515)) (node (lf 1053954476615417994) (lf 123157516910646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7852564517) (lf 1008905280899776564) (lf 7852564517) (lf 7852564517))) (node (node (lf 43431850270731) (lf 3293511) (lf 90169349013516) (lf 43431850270731)) (node (lf 64324987297813) (lf 112163273277516) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901350691461298487312) (lf 8264898036627138740254) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15772246187) (lf 139646433427528) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 3277175) (lf 114359276273686) (lf 1237015)) (node (lf 105565532897460) (lf 756683910557270032) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 86869741076510) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175194321) (lf 1130504670667014152) (lf 16175194321) (lf 16175194321))) (node (node (lf 95119098552453) (lf 14228414548) (lf 135252279214136) (lf 95119098552453)) (node (lf 1581247) (lf 123155906297886) (lf 1581247) (lf 1581247)) (node (lf 1843421) (lf 918828887084433452) (lf 1843421) (lf 1843421)) (node (lf 66528440393817) (lf 1130504672680280102) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675216444) (lf 16846340214) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 17046986878) (lf 134154378182736) (lf 96218610196615)) (node (lf 1026937276964839618) (lf 98967589650476) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587295) (lf 9371954890327439704108) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205138888510980100) (lf 3162407) (lf 8560036922513145774088) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 98966986227764) (lf 8781623070961850581072) (lf 95119232770189)) (node (lf 114912724033677) (lf 16107044936) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 1008906380142968886) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 3277145) (lf 8781388847497343172622) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 1144037463741677664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 7896017198347805163550) (lf 1744981) (lf 1744981)) (node (lf 132507057627309) (lf 1080981565829988430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551422750854) (lf 3408255) (lf 91270471270436) (lf 7896026205551422750854)) (node (lf 1466539) (lf 8264961079325340647440) (lf 1466539) (lf 1466539)) (node (lf 66526963769431) (lf 810740300225347624) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329415221) (lf 1130537656284774412) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 872488965) (lf 17114734785) (lf 1130537660042870852) (lf 872488965)) (node (lf 22542605918217) (lf 963877533244899358) (lf 7674737348549831868472) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 11677532206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843877) (lf 8265060175009817395246) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3391797) (lf 8560117987306438590472) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1144021519950659638) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028197556295) (lf 983118) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642343) (lf 954868682440998976) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940489) (lf 3309923) (lf 7305793436785970806798) (lf 9731940489)) (node (lf 135802102669463) (lf 116557896908816) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 86869740683294) (lf 119311307415701) (lf 119311307415701)) (node (lf 110620845065368920025317422) (lf 1008922872817385556) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14966579351) (lf 107212048400400) (lf 8560181053094384680996) (lf 14966579351)) (node (lf 1564735) (lf 918813497142902800) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 1080956277062434856) (lf 761939) (lf 761939)) (node (lf 134705476960436) (lf 1130522263658627092) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1130534362850115672) (lf 13221601413)) (node (lf 101716168319113) (lf 1008913530189774888) (lf 9003083065844430651448) (lf 101716168319113)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 864790092555223092) (lf 1990851) (lf 1990851))) (node (node (lf 9731940485) (lf 3473729) (lf 8781587002582412951560) (lf 9731940485)) (node (lf 7717969971) (lf 10939727944) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 15033401440) (lf 53331750395977) (lf 53331750395977)) (node (lf 131957033582820) (lf 139646433083464) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1243039678052057092) (lf 3408241) (lf 114359142055956) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 8264852992934283558928) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003799) (lf 954849990743326750) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856946257) (lf 1144037459111116896) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 319523) (lf 12886237248) (lf 8560262118987189125158) (lf 319523)) (node (lf 17114325175) (lf 1143993478646038544) (lf 17114325175) (lf 17114325175)) (node (lf 2056403) (lf 9371954888128416448552) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 1130534358420930582) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10134560903) (lf 3522833) (lf 7674485120582419595272) (lf 10134560903)) (node (lf 15772000427) (lf 1144008874291871788) (lf 9003074065242245660740) (lf 15772000427)) (node (lf 44535388872717) (lf 139650191573046) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 954863182198407222) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 3457357) (lf 108861046964236) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 131954482479182) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353681) (lf 9371702681051725103134) (lf 132506252353681) (lf 132506252353681)) (node (lf 68726792478765) (lf 1080976068271784012) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47832447049751) (lf 3408249) (lf 135249997512726) (lf 47832447049751)) (node (lf 499763) (lf 6715398548333900709904) (lf 499763) (lf 499763)) (node (lf 135804116164807) (lf 6715389554328785485864) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175145169) (lf 1130522262853320712) (lf 16175145169) (lf 16175145169))) (node (node (lf 125905424130181) (lf 14362894422) (lf 127556503011396) (lf 125905424130181)) (node (lf 581699) (lf 139648580960286) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 94566053642284) (lf 1826911) (lf 1826911)) (node (lf 66528440164409) (lf 1130522264866586662) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 1130522266074546232) (lf 1335429)) (node (lf 127004935774343) (lf 774708756708950046) (lf 130856380121176) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457348696) (lf 819750794927980590) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205152083120300036) (lf 3309863) (lf 108860778528776) (lf 9740205152083120300036)) (node (lf 130303739076749) (lf 918834390481076278) (lf 8781695128555888640080) (lf 130303739076749)) (node (lf 130306960629957) (lf 13690847308) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927463) (lf 918839882334961728) (lf 16040927463) (lf 16040927463))) (node (node (lf 1224988445433233416) (lf 3440987) (lf 107761669537806) (lf 1224988445433233416)) (node (lf 1499191) (lf 139648916504700) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 7527091324072197799966) (lf 64327403610133) (lf 64327403610133)) (node (lf 8855504637150434525356) (lf 1080987063388209230) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1548429) (lf 3539327) (lf 101166076067876) (lf 1548429)) (node (lf 4362575925) (lf 864770301345923088) (lf 4362575925) (lf 4362575925)) (node (lf 66526426865737) (lf 819747499211669544) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305913909) (lf 1130511268139532302) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1409392645) (lf 17047617728) (lf 1130531063107223622) (lf 1409392645)) (node (lf 57727112241161) (lf 86869472206878) (lf 9076689898154307928120) (lf 57727112241161)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1080959575597367342) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3506487) (lf 7969876220142187741192) (lf 13624500363)) (node (lf 96218744414351) (lf 1008913531800387648) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642313) (lf 112155421147208) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 936828446616682632) (lf 3228009) (lf 8560181040999756775438) (lf 936828446616682632)) (node (lf 105015642742935) (lf 9664659472) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 918821193455861790) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192058031) (lf 1144030862041350228) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 11275624488) (lf 107763280150566) (lf 1302673)) (node (lf 8523358271) (lf 79173159338000) (lf 8523358271) (lf 8523358271)) (node (lf 778315) (lf 8265060171711282511912) (lf 778315) (lf 778315)) (node (lf 69827109511255) (lf 1130537656821645332) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1130534363923857512) (lf 1105927)) (node (lf 828755251310133384) (lf 819749701120606252) (lf 8560181070686570725444) (lf 828755251310133384)) (node (lf 57730333745161) (lf 12080611380) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 963869282075738164) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758505101) (lf 3178821) (lf 9002983960264349253640) (lf 13758505101)) (node (lf 12282388627) (lf 139651063988296) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 139654083887216) (lf 53331750395921) (lf 53331750395921)) (node (lf 131957033582760) (lf 117656066375752) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 12147925139) (lf 3178869) (lf 8707800032884510294036) (lf 12147925139)) (node (lf 66524816023605) (lf 9371657637358869921808) (lf 66524816023605) (lf 66524816023605)) (node (lf 103366625961301253300994070) (lf 963857189998084126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662171728) (lf 138004682096667) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1368227) (lf 1335368) (lf 107764488110136) (lf 1368227)) (node (lf 1581121) (lf 98966650126366) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 8264952087519248678956) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 1130504672546062372) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11208351879) (lf 3293463) (lf 6124994647185017716744) (lf 11208351879)) (node (lf 1417261) (lf 95662746656814) (lf 8781587036667273412678) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 116561118134336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676901) (lf 100063880216630) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 3457359) (lf 134149814779916) (lf 96216999387275)) (node (lf 134702322573477) (lf 139651063988302) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430928) (lf 8264916051025648255006) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129722466349) (lf 954875279510765644) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615985488019) (lf 3539321) (lf 9076626829067826954262) (lf 100615985488019)) (node (lf 516139) (lf 8855220860888101011472) (lf 516139) (lf 516139)) (node (lf 135804653068439) (lf 6641611585233067819048) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852679251) (lf 1130537656016338952) (lf 7852679251) (lf 7852679251))) (node (node (lf 6641602578041397330052) (lf 15033983072) (lf 135253084520516) (lf 6641602578041397330052)) (node (lf 1630403) (lf 100066832859176) (lf 1630403) (lf 1630403)) (node (lf 6510338079) (lf 954857684640317484) (lf 6510338079) (lf 6510338079)) (node (lf 66527500640313) (lf 1130537658029604902) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 155653) (lf 1024123) (lf 16845946950) (lf 155653)) (node (lf 1368103) (lf 1335416) (lf 130855172161606) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 117659019165736) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6375989279) (lf 8855392013067104190508) (lf 6375989279) (lf 6375989279))) (node (node (lf 7305658333200028598407) (lf 3473695) (lf 90169080578056) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 1144021519413788718) (lf 8781623065464292442182) (lf 59926403915789)) (node (lf 130306155323595) (lf 12885917760) (lf 130306155323595) (lf 130306155323595)) (node (lf 1892455) (lf 100063880265782) (lf 1892455) (lf 1892455))) (node (node (lf 6420178585566483398790) (lf 3293523) (lf 7305793435686459179020) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 117660831416406) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150867) (lf 783713201815928862) (lf 14430150867) (lf 14430150867)) (node (lf 110016382146554406048989228) (lf 1008918475039309900) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782210711) (lf 3416479) (lf 8560226081394077073430) (lf 118209782210711)) (node (lf 1564861) (lf 7822230214356251344912) (lf 1564861) (lf 1564861)) (node (lf 9076770979996205891734) (lf 9371729708147047514152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 16845471756) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597575) (lf 17114783983) (lf 1130538758749208632) (lf 1597575)) (node (lf 6715398561535624495238) (lf 819744752982736926) (lf 130857722298476) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 131952938975276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321425) (lf 864786794020339758) (lf 15101321425) (lf 15101321425))) (node (node (lf 756683911430455428) (lf 3391789) (lf 130851011411976) (lf 756683911430455428)) (node (lf 8707709974640019669132) (lf 963877534855512118) (lf 8781695132953935151192) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 13691191372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911047) (lf 963875879145553984) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080250834952) (lf 3473761) (lf 129751902421006) (lf 1225023080250834952)) (node (lf 65424633258007) (lf 95667175669776) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 819742001653530654) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826572574799) (lf 139646433427534) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10551816850382935736334) (lf 878297594512916496) (lf 127554355527716) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 1008885487811231760) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509781) (lf 864783495485456424) (lf 123709622509781) (lf 123709622509781)) (node (lf 134706483601589) (lf 1130493676355878932) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 1130522267685158992) (lf 4630814725)) (node (lf 10920940896786378440740) (lf 878296496611885096) (lf 9076734934150581715000) (lf 10920940896786378440740)) (node (lf 48933166964745) (lf 139649654702126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 8855401021365870575662) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3391803) (lf 7969885227341442498568) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 13086867528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523155985) (lf 123159664394326) (lf 44535523155985) (lf 44535523155985)) (node (lf 108807751488355205487820840) (lf 1144026463994478664) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10134659219) (lf 3244397) (lf 9076734911060837531662) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 6420178585559972954128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 1080950779504345118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762366017710) (lf 9371954913417183887446) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15101075615) (lf 11678277678) (lf 129753513033766) (lf 15101075615)) (node (lf 8523341871) (lf 1008885489690476560) (lf 8523341871) (lf 8523341871)) (node (lf 1810643) (lf 8265096200508301541416) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 1130504671606538262) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 1130537662861443182) (lf 1543626759)) (node (lf 1044936279962452104) (lf 107213927071788) (lf 8560226106682844512324) (lf 1044936279962452104)) (node (lf 15772262603) (lf 12214452278) (lf 15772262603) (lf 15772262603)) (node (lf 7315693637) (lf 8265105214304626065460) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 3211591) (lf 78074720927756) (lf 13758734477)) (node (lf 31339638464533) (lf 1080976073842098252) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 6420223629252828135454) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726059) (lf 131949717749832) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295670933) (lf 3162487) (lf 101165136543766) (lf 14295670933)) (node (lf 101717107974313) (lf 8264898028930557345808) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748119) (lf 9371954882630858309662) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107217) (lf 1130493675550572552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88255274378863047984037892) (lf 1335374) (lf 129754720993336) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 10603839518) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369933) (lf 7896071249239915102252) (lf 8389369933) (lf 8389369933)) (node (lf 1144050110474928310) (lf 1130537657895387172) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 548871) (lf 2056427) (lf 16846258284) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1335420) (lf 127557308317776) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 11275305000) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 8855446056262632734764) (lf 15101321375) (lf 15101321375))) (node (node (lf 40133315338245) (lf 3260709) (lf 91268592222216) (lf 40133315338245)) (node (lf 11068532865973856059404) (lf 98966985883700) (lf 9076843028238220197958) (lf 11068532865973856059404)) (node (lf 130305886871693) (lf 14227767368) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274535) (lf 963870384137617462) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206245908614) (lf 3424599) (lf 8707836057283482812428) (lf 783713206245908614)) (node (lf 134702322458773) (lf 123158389522528) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 783713204634501150) (lf 14430134419) (lf 14430134419)) (node (lf 130307900154029) (lf 116556554731598) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 963870386419851410) (lf 3539325) (lf 8707836062781040951318) (lf 963870386419851410)) (node (lf 1564851) (lf 7084369458605781860368) (lf 1564851) (lf 1564851)) (node (lf 53332287348821) (lf 7822230227550390878248) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727597867123) (lf 1130522263121756172) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 1335443) (lf 17114718399) (lf 1130531062973005892) (lf 1335443)) (node (lf 8486322024707295297670) (lf 918841536971112478) (lf 7674728341350577111096) (lf 8486322024707295297670)) (node (lf 117661100425350) (lf 98967723868206) (lf 117661100425350) (lf 117661100425350)) (node (lf 15101272273) (lf 963865983540854830) (lf 15101272273) (lf 15101272273))) (node (node (lf 1006739467) (lf 3457327) (lf 7305739390291907379208) (lf 1006739467)) (node (lf 61026049810471) (lf 107214598504502) (lf 9003074076237361938520) (lf 61026049810471)) (node (lf 61028331806791) (lf 14362001486) (lf 61028331806791) (lf 61028331806791)) (node (lf 15503777959) (lf 1144019866924728384) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956873) (lf 3162467) (lf 7674674275065304383502) (lf 9731956873)) (node (lf 93696104730988573316399126) (lf 9664266256) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237829) (lf 7896071241543333707806) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826438324271) (lf 963886876812034132) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86441664369572064459407374) (lf 963877532305375248) (lf 135250937036836) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 918813494055895056) (lf 12685058221) (lf 12685058221)) (node (lf 15034163414) (lf 954855485617012776) (lf 15034163414) (lf 15034163414)) (node (lf 134706416484532) (lf 1130511268542185492) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 1130538760359821392) (lf 13221568645)) (node (lf 101716168335497) (lf 918841537642201128) (lf 9076770962947600744504) (lf 101716168335497)) (node (lf 44535120437257) (lf 112162266251316) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 819754093060210740) (lf 1990891) (lf 1990891))) (node (node (lf 11610988683) (lf 3375425) (lf 7969930263337716285448) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 131948912115779) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192783) (lf 139652339056726) (lf 62128917192783) (lf 62128917192783)) (node (lf 108807751488355205353373736) (lf 131948912164936) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161436819) (lf 3285391) (lf 9002983963562884136974) (lf 14161436819)) (node (lf 1515577) (lf 7526983229984559317008) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 7896161313535881281566) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144045712696983726) (lf 1080987063925211232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15101075601) (lf 12214255651) (lf 8707745999584586399782) (lf 15101075601)) (node (lf 17114341567) (lf 9372026932528314974224) (lf 17114341567) (lf 17114341567)) (node (lf 1827019) (lf 8855446054063609479208) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 1130522263792844822) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4764917767) (lf 3408145) (lf 7674476113383164837896) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 107213927415852) (lf 8707836088069808390212) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 131953610063926) (lf 1679437) (lf 1679437)) (node (lf 6778560549) (lf 864791189248278582) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3342663) (lf 91268860657676) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 1144026468625399884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353741) (lf 8855193846986918133790) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444023324234301610) (lf 139646433460296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650327059) (lf 3309943) (lf 118757322850326) (lf 30238650327059)) (node (lf 105565532897448) (lf 7084324422609508073488) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804250415303) (lf 1144001175227400222) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175177961) (lf 1130511267736879112) (lf 16175177961) (lf 16175177961))) (node (node (lf 125905692598437) (lf 14228676692) (lf 108864805060676) (lf 125905692598437)) (node (lf 1581245) (lf 131951999451166) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 94563235069996) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393785) (lf 1130511269750145062) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 1106053) (lf 14020088513050138345532) (lf 1130511270958104632) (lf 1106053)) (node (lf 127005338443943) (lf 17046683715) (lf 135253889826896) (lf 127005338443943)) (node (lf 954875284410613892) (lf 100067101294636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1843297) (lf 1080958476622889004) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3211559) (lf 8707610875103090622472) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 98966986260532) (lf 9002983999846767853648) (lf 130303739125925)) (node (lf 130306960662733) (lf 983112) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986798663) (lf 9371954895824997842998) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 3342681) (lf 91268994875406) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 131954482577520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158341) (lf 8264952079822667284510) (lf 64327135158341) (lf 64327135158341)) (node (lf 130307497500845) (lf 117655797940302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 3441023) (lf 6789149506826970382372) (lf 253979)) (node (lf 2056371) (lf 819734305340571664) (lf 2056371) (lf 2056371)) (node (lf 66526426882121) (lf 9371756729744811786280) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867093) (lf 1130538755796418572) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1409359877) (lf 17114603713) (lf 1130538759554515012) (lf 1409359877)) (node (lf 57727112241189) (lf 1008895937332641822) (lf 7969885253729721565240) (lf 57727112241189)) (node (lf 44535120453701) (lf 112161863598126) (lf 44535120453701) (lf 44535120453701)) (node (lf 843843) (lf 918829989817319470) (lf 843843) (lf 843843))) (node (node (lf 13624254603) (lf 3424565) (lf 9002839845076273135624) (lf 13624254603)) (node (lf 11142328842320922066958) (lf 918839882200670272) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 61028197556239) (lf 1015886) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528037642341) (lf 8855401031261475225664) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 114908697043081) (lf 3342691) (lf 8707745986390446866446) (lf 114908697043081)) (node (lf 100617327796375) (lf 117657408552976) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 1144001175227007006) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735787) (lf 1008922873085821012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12819095695) (lf 10940039198) (lf 8707836070477622345764) (lf 12819095695)) (node (lf 4362592311) (lf 9371864802941729341456) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 92367030386728) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 1130531059751780372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1130537661385048152) (lf 11074183301)) (node (lf 128105521160357) (lf 107213659013160) (lf 9076897063737167347768) (lf 128105521160357)) (node (lf 57730333810761) (lf 123157382692916) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 864790092823658548) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3506497) (lf 9002947931467330224136) (lf 95117487743109)) (node (lf 12282405043) (lf 13087211592) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 139653010145376) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080992019110461608) (lf 116556286296136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1243039680132456466) (lf 3457393) (lf 129752305074196) (lf 1243039680132456466)) (node (lf 66524816023607) (lf 8855148803294062952464) (lf 66524816023607) (lf 66524816023607)) (node (lf 65427317907527) (lf 8265105202209998159902) (lf 65427317907527) (lf 65427317907527)) (node (lf 62129856913489) (lf 1144037459111149664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 352291) (lf 12885450816) (lf 8707836071577133973542) (lf 352291)) (node (lf 12819226783) (lf 92369580261406) (lf 12819226783) (lf 12819226783)) (node (lf 2056395) (lf 92367299215400) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 1130537656955863062) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 8707502788712033533960) (lf 11208302727)) (node (lf 11745452171) (lf 1144021519279570988) (lf 7969930297422576746566) (lf 11745452171)) (node (lf 59928820162573) (lf 12885491776) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241445) (lf 963870381587365942) (lf 15638241445) (lf 15638241445))) (node (node (lf 43433863667727) (lf 3490125) (lf 114358605185036) (lf 43433863667727)) (node (lf 101716973740197) (lf 13087211598) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430988) (lf 7084324430306089467934) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722662989) (lf 112158239735884) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10256632915856606773254) (lf 3424633) (lf 7305739397988488773654) (lf 10256632915856606773254)) (node (lf 499755) (lf 783705504831881232) (lf 499755) (lf 499755)) (node (lf 118211661586583) (lf 7084324435803647606824) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587536) (lf 1130531058946473992) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413499013) (lf 15033172003) (lf 129755526299716) (lf 99517413499013)) (node (lf 614467) (lf 94569274638376) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 94566322077740) (lf 6510338135) (lf 6510338135)) (node (lf 66528306077785) (lf 1130531060959739942) (lf 66528306077785) (lf 66528306077785))))) (node (node (node (node (lf 1597573) (lf 14093884496544902529086) (lf 1130531062167699512) (lf 1597573)) (node (lf 100617059360903) (lf 878296495940796446) (lf 135254426697816) (lf 100617059360903)) (node (lf 1630279) (lf 11543363628) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348688) (lf 7896026214343152943150) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92918464454791) (lf 3326247) (lf 114358336749576) (lf 92918464454791)) (node (lf 846771849111306380) (lf 918841538581725238) (lf 9003056057440805912656) (lf 846771849111306380)) (node (lf 121509793800333) (lf 116561923440716) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577798375) (lf 8265060184905422045248) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389073414974177288) (lf 3318163) (lf 108861181181966) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 139651063988348) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 819741998834958366) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080994218401956012) (lf 123153356161102) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1810573) (lf 10939924496) (lf 107763145932836) (lf 1810573)) (node (lf 4362575917) (lf 864770301614358544) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 819747499480105000) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329300533) (lf 1130512367651176462) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483134469) (lf 17047486656) (lf 1130533262130511942) (lf 2483134469)) (node (lf 31338833158153) (lf 107212987891742) (lf 7969930289725995352120) (lf 31338833158153)) (node (lf 48933703852103) (lf 123156980039726) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 95665565319214) (lf 1925349) (lf 1925349))) (node (node (lf 909820592747806859) (lf 3522871) (lf 8560172030501967134728) (lf 909820592747806859)) (node (lf 131403384971431) (lf 105561169879104) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 131955623329876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528037642281) (lf 954875276826345544) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 3260777) (lf 7969930266636251168782) (lf 1204243)) (node (lf 135802505322663) (lf 9664692240) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 918821193724297246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735727) (lf 1144030862041382996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1581215) (lf 11543085091) (lf 108862791794726) (lf 1581215)) (node (lf 4228309039) (lf 1143993478645661712) (lf 4228309039) (lf 4228309039)) (node (lf 1007711) (lf 1008898681950814248) (lf 1007711) (lf 1007711)) (node (lf 69827109511223) (lf 1130538756333289492) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1130537662458789992) (lf 1006706695)) (node (lf 1044936279962468516) (lf 878301994438541356) (lf 8707755023276515573828) (lf 1044936279962468516)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 98964100153396) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 3195205) (lf 8707908112678497615880) (lf 112711552868493)) (node (lf 16308953267) (lf 112163272900684) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 1015928) (lf 62127843418129) (lf 62127843418129)) (node (lf 131957033566376) (lf 1144031961552699464) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 14295408787) (lf 3195253) (lf 8707836061681529323540) (lf 14295408787)) (node (lf 66524279119913) (lf 6420223621556246741008) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215151126) (lf 9371909846634584522782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662138960) (lf 1130480481410842632) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1400995) (lf 1597512) (lf 108863999754296) (lf 1400995)) (node (lf 1441187619047702584) (lf 100066161770526) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321741) (lf 810742499248603180) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365782) (lf 1130511269615927332) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 13355835527) (lf 3326231) (lf 82472499068936) (lf 13355835527)) (node (lf 24741897609229) (lf 107214061289518) (lf 9002947965552190685254) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 117660629778496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547845) (lf 1144014369366540342) (lf 16443547845) (lf 16443547845))) (node (node (lf 96216999387271) (lf 3539279) (lf 135249326424076) (lf 96216999387271)) (node (lf 134702322573461) (lf 1008922877850550356) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653840) (lf 774706005379743774) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 68726792429645) (lf 8265105227498765598796) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 118208171532435) (lf 3187075) (lf 8707745990788493377558) (lf 118208171532435)) (node (lf 516123) (lf 783705508053106704) (lf 516123) (lf 516123)) (node (lf 135804116066455) (lf 783718698971414568) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1130538755527983112) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113757855906) (lf 16107044899) (lf 114362497499206) (lf 8412526040113757855906)) (node (lf 1663171) (lf 105564391079976) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 1008900880974069804) (lf 6376054863) (lf 6376054863)) (node (lf 13872496543863466033208) (lf 1130538757541249062) (lf 13872496543863466033208) (lf 13872496543863466033208)))))) (node (node (node (node (node (lf 286725) (lf 1040507) (lf 16846028880) (lf 286725)) (node (lf 30239724216359) (lf 983107) (lf 134153707094086) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 123156577386536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523603999) (lf 954857687056285740) (lf 8523603999) (lf 8523603999))) (node (node (lf 1122313) (lf 3490079) (lf 6789140484234552836104) (lf 1122313)) (node (lf 11068316684945203691532) (lf 864790088998453300) (lf 9002983994349209714758) (lf 11068316684945203691532)) (node (lf 114912724082829) (lf 139650862661696) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944167) (lf 8265105215404137693238) (lf 7449944167) (lf 7449944167))) (node (node (lf 711647915559436422) (lf 3391829) (lf 7969930265536739541004) (lf 711647915559436422)) (node (lf 134702591025317) (lf 1080987068958376032) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309199059) (lf 7895990176750040891422) (lf 16309199059) (lf 16309199059)) (node (lf 110016824868412175078228012) (lf 1080976068808933452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118209782145159) (lf 3441021) (lf 8707800033984021921814) (lf 118209782145159)) (node (lf 1548467) (lf 8855247882485865283600) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061472918) (lf 6715425583125804515368) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 1130504670935449612) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1204363) (lf 17114783967) (lf 1130512371275055172) (lf 1204363)) (node (lf 8486322024707362447522) (lf 878301993499017246) (lf 134156257230956) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 11543707692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843423) (lf 9371810776238875213870) (lf 1843423) (lf 1843423))) (node (node (lf 92368171745412) (lf 3457325) (lf 134149546344456) (lf 92368171745412)) (node (lf 1062952877763625100) (lf 1008906383028650038) (lf 9003056061838852423768) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 13691224140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911015) (lf 1008911876090347584) (lf 16040911015) (lf 16040911015))) (node (node (lf 79724190736521) (lf 3490145) (lf 130851414065166) (lf 79724190736521)) (node (lf 65424633159703) (lf 98965710602256) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 819742001921966110) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826572574767) (lf 139646433460302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10551960965571011592206) (lf 107212047974416) (lf 129753378816036) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 1080943082922901520) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687700) (lf 864783495753891880) (lf 123159866687700) (lf 123159866687700)) (node (lf 134705544077493) (lf 1130494775867523092) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 3195139) (lf 1130531063778312272) (lf 9463472261)) (node (lf 101716168335525) (lf 92363808899107) (lf 8560262128882793775160) (lf 101716168335525)) (node (lf 57729259986953) (lf 100067638165556) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 963865986091106350) (lf 1990887) (lf 1990887))) (node (node (lf 9731940491) (lf 3473723) (lf 8560181037701221892104) (lf 9731940491)) (node (lf 1071952929991475342) (lf 116561319460936) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412361) (lf 131955757547606) (lf 53331750412361) (lf 53331750412361)) (node (lf 108807456308923179341512744) (lf 116553870327880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3162479) (lf 8560262105793049591822) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 6641539514444890226704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834291348) (lf 86869472296990) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1080995317913796782) (lf 1080981566635507798) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1581201) (lf 13087653934) (lf 135251071254566) (lf 1581201)) (node (lf 8523341855) (lf 9371954874934276915216) (lf 8523341855) (lf 8523341855)) (node (lf 1810635) (lf 954855488033030184) (lf 1810635) (lf 1810635)) (node (lf 69826975162423) (lf 1130511268676403222) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 1130538762373087342) (lf 2617368583)) (node (lf 1400875) (lf 1008900885470511148) (lf 8707800059272789360708) (lf 1400875)) (node (lf 13758980235) (lf 116560447045686) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 963869284357554228) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3227975) (lf 82472767504396) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 112161125761100) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553310987325458780586000) (lf 6641584558137745408030) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040943819) (lf 1144046255204073544) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136283269) (lf 3211639) (lf 107762206408726) (lf 117110136283269)) (node (lf 106115288719529) (lf 8855193839290336739344) (lf 106115288719529) (lf 106115288719529)) (node (lf 122610110881991) (lf 1080950780041494558) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194345) (lf 1130494775062216712) (lf 16175194345) (lf 16175194345))) (node (node (lf 88255274414891845003001860) (lf 639043) (lf 130854232637496) (lf 88255274414891845003001860)) (node (lf 175926223011896) (lf 116558836432926) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101305045) (lf 8265006130714777223212) (lf 15101305045) (lf 15101305045)) (node (lf 9372058511608756486326) (lf 1130538757407031332) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 286739) (lf 14020088513050675347548) (lf 16846274670) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1015875) (lf 129756331606096) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 139649252048936) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587351) (lf 1008900882584829996) (lf 17114587351) (lf 17114587351))) (node (node (lf 40134926016521) (lf 3309861) (lf 6789149491433807593480) (lf 40134926016521)) (node (lf 90673421238057828838834188) (lf 107214463942708) (lf 8560262142076933308496) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 14362001480) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986864231) (lf 9371909859828724056118) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 3490135) (lf 82472901722126) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 123156242071648) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 783713204902936606) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 1144030862041055310) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963870385950048390) (lf 3359103) (lf 9002983967960930648086) (lf 963870385950048390)) (node (lf 1564843) (lf 7527091316375616405520) (lf 1564843) (lf 1564843)) (node (lf 66526426882133) (lf 8264952085320225423400) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306159669) (lf 1130531059214909452) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 7158066364012550996100) (lf 9408965512754617893054) (lf 1130533261996294212) (lf 7158066364012550996100)) (node (lf 1384489) (lf 107212987547678) (lf 7969876246530466807864) (lf 1384489)) (node (lf 126457193447558) (lf 100067235512366) (lf 126457193447558) (lf 126457193447558)) (node (lf 1843417) (lf 1080959575597318190) (lf 1843417) (lf 1843417))) (node (node (lf 2885804043) (lf 3506479) (lf 7674674271766769500168) (lf 2885804043)) (node (lf 61026049777679) (lf 100066497888310) (lf 9076897081329353392216) (lf 61026049777679)) (node (lf 44535523106831) (lf 15033172046) (lf 44535523106831) (lf 44535523106831)) (node (lf 9076870068535266164902) (lf 7896161332227578953792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114908697059465) (lf 3195235) (lf 7969822180245194080270) (lf 114908697059465)) (node (lf 101717107859607) (lf 112159850332176) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 86866653675550) (lf 121510599237781) (lf 121510599237781)) (node (lf 61030076637231) (lf 9371909876321398472788) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10671546511) (lf 1080971122617221136) (lf 8560118002699601379364) (lf 10671546511)) (node (lf 1548469) (lf 8855355968876922372112) (lf 1548469) (lf 1548469)) (node (lf 15034163412) (lf 963862685005971496) (lf 15034163412) (lf 15034163412)) (node (lf 1103514964915290292) (lf 1130512368053829652) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 1130531064315183192) (lf 10000375941)) (node (lf 128105521160359) (lf 1008898681950502947) (lf 9003056044246666379320) (lf 128105521160359)) (node (lf 57730333745221) (lf 12080234548) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 7896026217641687826484) (lf 1925315) (lf 1925315))) (node (node (lf 13758472331) (lf 3408193) (lf 8560226073697495678984) (lf 13758472331)) (node (lf 1466419) (lf 131954482479176) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 131956428636256) (lf 53331750412305) (lf 53331750412305)) (node (lf 132506789404841) (lf 8053702728) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 945853788350218387) (lf 3342703) (lf 90169885884436) (lf 945853788350218387)) (node (lf 35737953558581) (lf 711647911196475408) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254295) (lf 8855392005370522796062) (lf 65426915254295) (lf 65426915254295)) (node (lf 1974385) (lf 1080987064193646688) (lf 1974385) (lf 1974385))) (node (node (lf 123158188507280) (lf 12215148598) (lf 7969930279830390702118) (lf 123158188507280)) (node (lf 12819292335) (lf 79173159682064) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 1008898683561574440) (lf 2056415) (lf 2056415)) (node (lf 140204310421719) (lf 1130531059885998102) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4765048839) (lf 3457297) (lf 8707493781512778776584) (lf 4765048839)) (node (lf 11745468587) (lf 94568939749420) (lf 9002983993249698086980) (lf 11745468587)) (node (lf 59928551710789) (lf 12214796342) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906709733) (lf 864791192066850870) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3375437) (lf 101164465455116) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 116561319460942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556881) (lf 756691606870229022) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941613) (lf 963882476215320652) (lf 1941613) (lf 1941613))) (node (node (lf 47830836371475) (lf 3342711) (lf 127553416003606) (lf 47830836371475)) (node (lf 105565532881064) (lf 774698305577123856) (lf 105565532881064) (lf 105565532881064)) (node (lf 119311441649815) (lf 1144001175227432990) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856721) (lf 1130512367248523272) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99517145063557) (lf 14362632278) (lf 114362363281476) (lf 99517145063557)) (node (lf 1581241) (lf 10604183582) (lf 1581241) (lf 1581241)) (node (lf 1810645) (lf 1008900880974020652) (lf 1810645) (lf 1810645)) (node (lf 66528440295513) (lf 1130512369261789222) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 1138821) (lf 114852565098911132447113276) (lf 1130512370469748792) (lf 1138821)) (node (lf 100616656707719) (lf 17047249022) (lf 127557845188696) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 105564659515436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738600517712) (lf 94566322470956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205152082650513412) (lf 3227943) (lf 101164197019656) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 100060390514742) (lf 9076770976141740277840) (lf 130303739125901)) (node (lf 121510062301325) (lf 1015880) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798631) (lf 1144014369366966326) (lf 7986798631) (lf 7986798631))) (node (node (lf 44531361898505) (lf 3359067) (lf 7674593210272011567118) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 10939760760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 9371756724247253647390) (lf 64327403610181) (lf 64327403610181)) (node (lf 1080994218402152652) (lf 117656066375758) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220749) (lf 3473791) (lf 8560036937906308562980) (lf 1220749)) (node (lf 2056363) (lf 7822284257551779889168) (lf 2056363) (lf 2056363)) (node (lf 53332287332425) (lf 819747495990444072) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867061) (lf 1130484879860072462) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 2483101701) (lf 16175079617) (lf 1130517868967493702) (lf 2483101701)) (node (lf 31338833174537) (lf 1008913529518686238) (lf 8560181064089500958776) (lf 31338833174537)) (node (lf 48933166964805) (lf 11677581358) (lf 48933166964805) (lf 48933166964805)) (node (lf 942147) (lf 963865983540903982) (lf 942147) (lf 942147))) (node (node (lf 11476787339) (lf 3359031) (lf 7305793433487435923464) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 105558351306816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 61028197523471) (lf 17046683726) (lf 61028197523471) (lf 61028197523471)) (node (lf 66527500738633) (lf 963875881427320896) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 3178857) (lf 7674737325460087685134) (lf 14026940557)) (node (lf 135801968418983) (lf 123154966773776) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 7896125284738862252062) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192090799) (lf 9371954912317672259668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14966579343) (lf 10603749406) (lf 8707908128071660404772) (lf 14966579343)) (node (lf 4362592303) (lf 1080943082922950672) (lf 4362592303) (lf 4362592303)) (node (lf 1007709) (lf 92367298822184) (lf 1007709) (lf 1007709)) (node (lf 69827109511283) (lf 1130533258775068692) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 1130538760896692312) (lf 13221666949)) (node (lf 128104447385737) (lf 783720904101576748) (lf 7674737355146901635140) (lf 128104447385737)) (node (lf 48933703852041) (lf 131953475846196) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 98961281581108) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787525) (lf 3522881) (lf 8560262102494514708488) (lf 112709673787525)) (node (lf 12148170899) (lf 13087244360) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 16107110512) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080992019110461608) (lf 116556554731592) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182981059645083369476) (lf 3482023) (lf 8707745989688981749780) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 711647914015047696) (lf 66524279136297) (lf 66524279136297)) (node (lf 65426780905495) (lf 8855401012569777553438) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695761) (lf 139646433460344) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 417827) (lf 13087801408) (lf 9002983976757023670310) (lf 417827)) (node (lf 17114325167) (lf 94568603549726) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967398977738) (lf 1144006672785539112) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204310323383) (lf 1130538756467507222) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 81372987424776) (lf 13355786375)) (node (lf 15772016811) (lf 95668450951214) (lf 8560226107782356140102) (lf 15772016811)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443613413) (lf 1080963973643829302) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370651179753903570950) (lf 3539277) (lf 118756651761676) (lf 81605370651179753903570950)) (node (lf 134702591025331) (lf 10939760718) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734800) (lf 774706002158518302) (lf 123159329734800) (lf 123159329734800)) (node (lf 68727060930637) (lf 112158508171340) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777044238822162438) (lf 3449251) (lf 7969822184643240591382) (lf 10256777044238822162438)) (node (lf 499739) (lf 783705505234534416) (lf 499739) (lf 499739)) (node (lf 135804653068487) (lf 774711500119310376) (lf 135804653068487) (lf 135804653068487)) (node (lf 1990771) (lf 1130533257969762312) (lf 1990771) (lf 1990771))) (node (node (lf 125906229502117) (lf 15033720928) (lf 130855037943876) (lf 125906229502117)) (node (lf 680003) (lf 95668786282536) (lf 680003) (lf 680003)) (node (lf 6510338127) (lf 1144008871808401452) (lf 6510338127) (lf 6510338127)) (node (lf 66528306077753) (lf 1130533259983028262) (lf 66528306077753) (lf 66528306077753))))) (node (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 1130533261190987832) (lf 1138823)) (node (lf 127005875364007) (lf 878297595452440606) (lf 129757942218856) (lf 127005875364007)) (node (lf 47834058006599) (lf 116559775957036) (lf 47834058006599) (lf 47834058006599)) (node (lf 1585320401457315920) (lf 8264961095818015064110) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3424553) (lf 118756383326216) (lf 92918464454789)) (node (lf 1062952877763674276) (lf 100066497511478) (lf 8781713142954398154832) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 117661435084876) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638257863) (lf 8855355995265201438784) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389073414974177288) (lf 3375457) (lf 114358739402766) (lf 10035389073414974177288)) (node (lf 65424767508519) (lf 86871082516496) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 7822239229252087496734) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1067481769849749676) (lf 123153624596558) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14832279693) (lf 9664225296) (lf 108862657576996) (lf 14832279693)) (node (lf 8389140541) (lf 918813493921644560) (lf 8389140541) (lf 8389140541)) (node (lf 103972048137830297584173128) (lf 864783492264230952) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 68727329169461) (lf 1130517865209397262) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630618117) (lf 139654084690112) (lf 1130534361642156102) (lf 4630618117)) (node (lf 57728185999397) (lf 89620801880094) (lf 8560226100085774745656) (lf 57728185999397)) (node (lf 57729796874311) (lf 131953073193006) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 8265096203806836424750) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3178809) (lf 8707745983091911983112) (lf 1155085)) (node (lf 131403384971407) (lf 112163272884296) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 14228062292) (lf 1712209) (lf 1712209)) (node (lf 62129453998121) (lf 1008918473160097864) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 3309929) (lf 8560226076996030562318) (lf 1543675923)) (node (lf 135801968320663) (lf 139647641436176) (lf 135801968320663) (lf 135801968320663)) (node (lf 8117540287063797563540) (lf 954849988058923038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773485231) (lf 8855446079352376918102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1843359) (lf 11544059948) (lf 114360350015526) (lf 1843359)) (node (lf 4228309023) (lf 954842293893496848) (lf 4228309023) (lf 4228309023)) (node (lf 778267) (lf 1080956277062484008) (lf 778267) (lf 778267)) (node (lf 66528440148023) (lf 1130493676490096662) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1130538761970434152) (lf 1543577607)) (node (lf 1044928033423917192) (lf 107213927022636) (lf 8781541999571487998020) (lf 1044928033423917192)) (node (lf 5302231115) (lf 105565330604086) (lf 5302231115) (lf 5302231115)) (node (lf 7047258181) (lf 1144013269854912564) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988677) (lf 3293509) (lf 9003056017858387312648) (lf 11610988677)) (node (lf 16308920467) (lf 954875284275494988) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 17046683768) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449976939) (lf 1080987063388209224) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 3228021) (lf 90170020102166) (lf 117110136283283)) (node (lf 66524816023593) (lf 6641584550441164013584) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038939215052822) (lf 8855446048566051340318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1657386792527921232) (lf 1130481580922486792) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1466531) (lf 13690830883) (lf 114361557975096) (lf 1466531)) (node (lf 1441187619047702584) (lf 105563719991326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389402717) (lf 819749695013699628) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280365750) (lf 1130512369127571492) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11208417415) (lf 3359007) (lf 7305586267904576503816) (lf 11208417415)) (node (lf 59926403964965) (lf 1008913530592428078) (lf 9076734941847163109446) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 123158187999296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 8265060179407863906358) (lf 16443547813) (lf 16443547813))) (node (node (lf 96217938927759) (lf 3178833) (lf 7969822179145682452492) (lf 96217938927759)) (node (lf 103916265447589) (lf 116559172272212) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 774706005648179230) (lf 1728595) (lf 1728595)) (node (lf 68726792429613) (lf 963882478765523020) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118209782145171) (lf 3219847) (lf 7674737329858134196246) (lf 118209782145171)) (node (lf 1007679) (lf 783705508321542160) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061571270) (lf 8264925063722461151272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 1130484879725854732) (lf 16443662547) (lf 16443662547))) (node (node (lf 8412490009117514285188) (lf 16107462768) (lf 118760544075846) (lf 8412490009117514285188)) (node (lf 1728707) (lf 11274879016) (lf 1728707) (lf 1728707)) (node (lf 8523604055) (lf 94566053691436) (lf 8523604055) (lf 8523604055)) (node (lf 13872496543862660726840) (lf 12348489755) (lf 13872496543862660726840) (lf 13872496543862660726840)))))) (node (node (node (node (node (lf 548869) (lf 2089211) (lf 16846094424) (lf 548869)) (node (lf 88859811120685952419553314) (lf 1597560) (lf 135253218738246) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 131952670539816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 954857687324721196) (lf 15101321431) (lf 15101321431))) (node (node (lf 22541129293831) (lf 3178789) (lf 8560027915313891016712) (lf 22541129293831)) (node (lf 11068532865973856059428) (lf 918833290969448500) (lf 9076770970644182138950) (lf 11068532865973856059428)) (node (lf 130305886871749) (lf 13690830920) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986815079) (lf 8855401025763917086774) (lf 7986815079) (lf 7986815079))) (node (node (lf 783705509597364358) (lf 3424597) (lf 8560226075896518934540) (lf 783705509597364358)) (node (lf 134702591025301) (lf 123153356161059) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916691) (lf 8264925058224903012382) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873101) (lf 963886874261880910) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 819742003734659206) (lf 3473789) (lf 9076734915458884042774) (lf 819742003734659206)) (node (lf 1548459) (lf 810727105817378832) (lf 1548459) (lf 1548459)) (node (lf 9076798001593970114710) (lf 810740296735686696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 1130511268005314572) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 17114783935) (lf 1130517868833275972) (lf 1335435)) (node (lf 8486285992611741450374) (lf 89620801454110) (lf 135255768875116) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 11543740460) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101305049) (lf 918829986596061230) (lf 15101305049) (lf 15101305049))) (node (node (lf 92368641532038) (lf 3522861) (lf 135249057988616) (lf 92368641532038)) (node (lf 1433647) (lf 1008913531129298998) (lf 9076843038133824847960) (lf 1433647)) (node (lf 8707854107422429315212) (lf 139651667968076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781959) (lf 105561169969216) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956877) (lf 3514795) (lf 134149948997646) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 100065222246416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 9371765731446508404766) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856700463) (lf 8855401042256591503444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10551960982613777399830) (lf 918841536031588368) (lf 130852890460196) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 79172890853392) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687700) (lf 918826688061177896) (lf 123159866687700) (lf 123159866687700)) (node (lf 134706416615636) (lf 16845537300) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 1130534362313244752) (lf 10000343173)) (node (lf 92919941079177) (lf 92363809120296) (lf 8781623057767711047736) (lf 92919941079177)) (node (lf 48933703852101) (lf 105565196386356) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 9371909855430677545006) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3522875) (lf 8707754990291166740488) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 117658683621448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434569) (lf 14362280022) (lf 62127843434569) (lf 62127843434569)) (node (lf 108807751456828358694338600) (lf 117653516173384) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013723795) (lf 3211631) (lf 8707836058382994440206) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 6715326490739862650896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 86869740732446) (lf 1761367) (lf 1761367)) (node (lf 1144046262788374702) (lf 9372026971011221946454) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1843345) (lf 12080930868) (lf 8560118003799113007142) (lf 1843345)) (node (lf 12953575607) (lf 1080943083460100112) (lf 12953575607) (lf 12953575607)) (node (lf 2056413) (lf 954855488301465640) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 1130512368188047382) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 1130538762775740532) (lf 4764852231)) (node (lf 3154485291) (lf 1008913530458210348) (lf 9002947964452679057476) (lf 3154485291)) (node (lf 15772246155) (lf 117659958689846) (lf 15772246155) (lf 15772246155)) (node (lf 7852564549) (lf 1008905280631341108) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 3260743) (lf 8707538819708075819020) (lf 1171471)) (node (lf 64325255864341) (lf 112163273244748) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901283135817486237712) (lf 756691603649003550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040943787) (lf 8322482248) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087049461892) (lf 3252619) (lf 108861718052886) (lf 954862087049461892)) (node (lf 106115288703145) (lf 756683910288834576) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653084887) (lf 1080950780309930014) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074449) (lf 16845438984) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99517413531813) (lf 1597518) (lf 134152767569976) (lf 99517413531813)) (node (lf 12953575609) (lf 117658348077086) (lf 12953575609) (lf 12953575609)) (node (lf 15101305037) (lf 864785694508711980) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393833) (lf 16845684774) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 548883) (lf 14020088513050675347516) (lf 16846323828) (lf 548883)) (node (lf 100617059377319) (lf 1597564) (lf 130855843250256) (lf 100617059377319)) (node (lf 125907840311429) (lf 95669054717996) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 1008900882853265452) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740061023700435124228) (lf 3326245) (lf 7305658325498614562824) (lf 9740061023700435124228)) (node (lf 11068532865973856010252) (lf 954862087988478004) (lf 8707836094666878156880) (lf 11068532865973856010252)) (node (lf 130306155323589) (lf 15033172040) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 8855446061760190873654) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 3211609) (lf 90169483231246) (lf 1187857)) (node (lf 9002857885867424759972) (lf 1144037461594194016) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 810734799580200990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823917) (lf 1008923970718318670) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851398) (lf 3383707) (lf 9076843001849941131286) (lf 963870386419851398)) (node (lf 2056383) (lf 819734302253563920) (lf 2056383) (lf 2056383)) (node (lf 53332287348809) (lf 810740299956912168) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329415253) (lf 1130534357749841932) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1089541) (lf 17114734817) (lf 1130534361507938372) (lf 1089541)) (node (lf 31338833174565) (lf 954870333990141982) (lf 8560172056890246201400) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843409) (lf 1144009971320029230) (lf 1843409) (lf 1843409))) (node (node (lf 9597722763) (lf 3522863) (lf 7969822176946659196936) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 1144014371850010678) (lf 9076897090125446414440) (lf 11142112669538808283150)) (node (lf 61028331806735) (lf 16107044942) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 954868682172563520) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3228003) (lf 9002839848374808018958) (lf 14026940559)) (node (lf 135802102669479) (lf 9664315408) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 86869472247838) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826438094895) (lf 8855446078252865290324) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12819095703) (lf 107212048367632) (lf 8707745998485074772004) (lf 12819095703)) (node (lf 1548461) (lf 918813496874467344) (lf 1548461) (lf 1548461)) (node (lf 778333) (lf 1008898681950765096) (lf 778333) (lf 778333)) (node (lf 1103514964915290292) (lf 1130517865612050452) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1130533263338471512) (lf 11074117765)) (node (lf 128104447402121) (lf 1008898686447255592) (lf 9076843020541638803512) (lf 128104447402121)) (node (lf 48933166948361) (lf 116560312827956) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 7822284277342989189172) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835723) (lf 3440961) (lf 8707800026287440527368) (lf 112711552835723)) (node (lf 3691421747) (lf 8053653539) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434513) (lf 15033368672) (lf 62127843434513) (lf 62127843434513)) (node (lf 132506789388457) (lf 8322138184) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 3375473) (lf 91269397528596) (lf 1220629)) (node (lf 66524279136309) (lf 7822131135164449013776) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426781003847) (lf 954849990474891294) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856946281) (lf 123153624793184) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 303139) (lf 12214362166) (lf 8707800042780114944038) (lf 303139)) (node (lf 12819292319) (lf 1143993478646005776) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 1008898683830009896) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 1130533258909286422) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9597689991) (lf 3490065) (lf 78074452492296) (lf 9597689991)) (node (lf 11611234443) (lf 107213927448620) (lf 8707908145663846449220) (lf 11611234443)) (node (lf 59928820162629) (lf 12214829110) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 100060793208886) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863553039) (lf 3391821) (lf 107761535320076) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 117660831105102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579089) (lf 756691607138664478) (lf 132505178579089) (lf 132505178579089)) (node (lf 68726792478797) (lf 1008918473160114252) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 30238650327047) (lf 3375481) (lf 129752439291926) (lf 30238650327047)) (node (lf 516157) (lf 774698309066784784) (lf 516157) (lf 516157)) (node (lf 135804250415255) (lf 6641602578033813061672) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175177937) (lf 1130517864806744072) (lf 16175177937) (lf 16175177937))) (node (node (lf 125906229469349) (lf 14362001475) (lf 118760409858116) (lf 125906229469349)) (node (lf 565315) (lf 10604216350) (lf 565315) (lf 565315)) (node (lf 1810637) (lf 1080958476085690412) (lf 1810637) (lf 1810637)) (node (lf 66528440295481) (lf 1130517866820010022) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1130517868027969592) (lf 1204357)) (node (lf 127005875314855) (lf 878294296917508126) (lf 129756868477016) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 11543314476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738600517712) (lf 1144008871808794668) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740205152083120300038) (lf 3260711) (lf 107761266884616) (lf 9740205152083120300038)) (node (lf 130304812884133) (lf 107214598111286) (lf 8707908152260916215888) (lf 130304812884133)) (node (lf 130306155323533) (lf 17046683720) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 105558351347776) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361882121) (lf 3391835) (lf 101164599672846) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 13087244408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 819741998432305182) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080994218402152620) (lf 1144031961552699470) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1810581) (lf 3506559) (lf 8707610890496253411364) (lf 1810581)) (node (lf 1126004373065187498) (lf 7896071233846752313360) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 66526963769429) (lf 8264961092519480180776) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306044981) (lf 16845488142) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 4630585349) (lf 17047617760) (lf 1130522267014070342) (lf 4630585349)) (node (lf 57728185999399) (lf 1080971123556745246) (lf 9002902921859335503928) (lf 57728185999399)) (node (lf 57729259987013) (lf 116559910174766) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 1008901980485697582) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3424567) (lf 7674728314962298044424) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 954868679756505152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100948774286038799349235726) (lf 117661971955796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 57731139051561) (lf 105561438748736) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14026940553) (lf 3211625) (lf 7969885230639977381902) (lf 14026940553)) (node (lf 135801968418967) (lf 131951059927056) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 8265060166213724373022) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735783) (lf 1080980467123880020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 999903581552427150) (lf 13087522846) (lf 101166210285606) (lf 999903581552427150)) (node (lf 4362592287) (lf 79172890902544) (lf 4362592287) (lf 4362592287)) (node (lf 761883) (lf 1144006672785145896) (lf 761883) (lf 761883)) (node (lf 66528440377399) (lf 1130534358286712852) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 1130533264412213352) (lf 13221798021)) (node (lf 128105521160329) (lf 878300894926897196) (lf 7969885260326791331908) (lf 128105521160329)) (node (lf 57729796874249) (lf 12080578612) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 954862082686779444) (lf 1876069) (lf 1876069))) (node (node (lf 11611021453) (lf 3547567) (lf 8707836055084459556872) (lf 11611021453)) (node (lf 16308936883) (lf 139648916504648) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 16107143280) (lf 62128917192781) (lf 62128917192781)) (node (lf 128108541542568) (lf 117655797940296) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1243039680132456452) (lf 3506545) (lf 7969930269934786052116) (lf 1243039680132456452)) (node (lf 35737953542185) (lf 711647914283483152) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151174) (lf 963857189729648670) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657386792662171752) (lf 138001057775643) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1351843) (lf 589859) (lf 8707908129171172032550) (lf 1351843)) (node (lf 17114325151) (lf 95668115193886) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 8264925065921484406828) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 16845668388) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10134610055) (lf 3277079) (lf 8707529810309797806088) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 107214061240366) (lf 8707800060372300988486) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 12885540928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676933) (lf 100063611781174) (lf 15906676933) (lf 15906676933))) (node (node (lf 81605370723237347941498886) (lf 3359055) (lf 129751768203276) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 13087244366) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653840) (lf 7895981169550786134046) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 68727060930605) (lf 8265096220299510841420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517546408279781031942) (lf 3506553) (lf 9002839852772854530070) (lf 84023517546408279781031942)) (node (lf 516147) (lf 7895990169053459496976) (lf 516147) (lf 516147)) (node (lf 122609976533143) (lf 8264916056523206393896) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913395) (lf 1130534357481406472) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229436549) (lf 15033172035) (lf 134153572876356) (lf 125906229436549)) (node (lf 1614019) (lf 98967321215016) (lf 1614019) (lf 1614019)) (node (lf 8523620447) (lf 8265060173910305767468) (lf 8523620447) (lf 8523620447)) (node (lf 66528305946681) (lf 1130534359494672422) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 1130534360702631992) (lf 1204359)) (node (lf 127005338427527) (lf 810737553727979550) (lf 130857453863016) (lf 127005338427527)) (node (lf 98531217821735768226848834) (lf 117659287601196) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1585320401323098192) (lf 819750797746552878) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 756683911430455428) (lf 3326251) (lf 127552476479496) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 100060793167926) (lf 9003074071839315427408) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257831) (lf 918839885153534016) (lf 15638257831) (lf 15638257831))) (node (node (lf 1225023080250851340) (lf 3408225) (lf 118756785979406) (lf 1225023080250851340)) (node (lf 65424767508503) (lf 92368640737296) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632852) (lf 7896026205547059920926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080994217999302828) (lf 1144037459110920270) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 120958896734348) (lf 878288798419763216) (lf 114360215797796) (lf 120958896734348)) (node (lf 4094074925) (lf 79170072281104) (lf 4094074925) (lf 4094074925)) (node (lf 12691900407449987498068) (lf 864783492666884136) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187077582389332) (lf 1130534357884059662) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 2483200005) (lf 139654084690112) (lf 1130537660177088582) (lf 2483200005)) (node (lf 57727112224777) (lf 107212987924510) (lf 8707800052675719594040) (lf 57727112224777)) (node (lf 44535120453641) (lf 11677925422) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 954858786836348974) (lf 1876163) (lf 1876163))) (node (node (lf 42332338626571) (lf 3277113) (lf 9002893888271801679880) (lf 42332338626571)) (node (lf 131403384938639) (lf 10939383880) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 14228095060) (lf 53331750412365) (lf 53331750412365)) (node (lf 66527500509225) (lf 1080976068271767624) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3422740499) (lf 3342697) (lf 8707800029585975410702) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 6198817656675055681552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 963857187447881758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452463) (lf 1008923972329013334) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12953313425) (lf 13087637548) (lf 118758396592166) (lf 12953313425)) (node (lf 8523341879) (lf 954842294161932304) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825608356753915930) (lf 92367030435880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260759) (lf 1130494776001740822) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 1130534364192292972) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 918841537910636588) (lf 9002902928456405270596) (lf 8560118005452542083208)) (node (lf 5167996939) (lf 12214403126) (lf 5167996939) (lf 5167996939)) (node (lf 7047258149) (lf 1008905279020580916) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758472325) (lf 3342661) (lf 8781713103371979554824) (lf 13758472325)) (node (lf 8929043885775664726162) (lf 1008918477656555596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 17046683772) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960235) (lf 123153356161096) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925125) (lf 3277173) (lf 91269531746326) (lf 12147925125)) (node (lf 11511308765289750364200) (lf 7084306408210998558736) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 119311441748167) (lf 1008893186003435550) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 1130484879457419272) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351717) (lf 13691805772) (lf 118759604551736) (lf 1351717)) (node (lf 1441187619047702584) (lf 10603790366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 8264961094718503436332) (lf 6241820749) (lf 6241820749)) (node (lf 1144050111280234678) (lf 1130522264732368932) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 13355901063) (lf 3408159) (lf 8707538817509052563464) (lf 13355901063)) (node (lf 59926403964941) (lf 107214061633582) (lf 8560262136579375169606) (lf 59926403964941)) (node (lf 100344827939109294114897932) (lf 131954281152576) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15369543845) (lf 1008906378532208694) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911371) (lf 3211601) (lf 8707691942095406694412) (lf 96217938911371)) (node (lf 103916265447573) (lf 116559172304980) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 6641611579735509680158) (lf 5839167571) (lf 5839167571)) (node (lf 68726792233005) (lf 8855446073854818779212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615985488007) (lf 3375485) (lf 8560181045397803286550) (lf 100615985488007)) (node (lf 417835) (lf 9371729694952907980816) (lf 417835) (lf 417835)) (node (lf 8191327264458147414166) (lf 783718702192640040) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 1130485979237498892) (lf 16443662515) (lf 16443662515))) (node (node (lf 8412526037914533249156) (lf 16107724912) (lf 127556637229126) (lf 8412526037914533249156)) (node (lf 1613893) (lf 112161460944936) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 94566322126892) (lf 6376054815) (lf 6376054815)) (node (lf 13872496542763149099064) (lf 16845832248) (lf 13872496542763149099064) (lf 13872496542763149099064)))))))
set_option maxRecDepth 524288 in
private def p37385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ea9f5c7f90fe649029f4c77b27ad4f9e0b18310820702bc08153e5815e03923f1c80710751f7e3ef86450fc54f8e906920f0e9e482a9f0c1d904571aa411553df87924cca9eec999118f0e0446b88c6a7b7264c45bc975116d4f663de87b918e14f5e35088230fb94f563ee87db067a15fa9e9c5050f0d256e4be895aa6ff02bc0825221a6fe48829e8c1db04de00b29dec06127794f3e18e820aa79b008432a53cb8d2e10861f88420a55b4ab43fa87f324954ab692987f925594f261f8806d0845257e445894b12bd4f1e1698396a78b1fac3f49244a7870764352865497131d2442d4b83a7862e243c98b82a7871e543cc8bbe911322244be885ca7831d2449a53bfa74e23f29dec3f10842024c470c8e112f6216a215c01f08554eee80787e720214ee622b843d1ed94ede13682c0a76b132c2718b60a76740841718fb8920f25d448352cd90064b329d8c3f7275f012c20b53ad8caa20243c085d4a7570d4c6374981876a0f72427c981109e247c30c4973930a1fec428c85112e54ea61ce880e880b0fbc20253a792f623829d2c31d1b294e8e0e781e2901f200c40753a180e202829cfc25b04c60844050539d90060e84407539990124e629cdc3ef0cba112420253998efa175245ec65d089a1b1a448c35f112225ec45e539784da02d4081538da71a18629cac193078203cc0d44849876a21229c9c3a30dfe204a9c8c39d0bba17cc9c7c61b271b0f8423fc925124e234a23dc47b0b6611fa9c5c5e30dea4b329c4c55b26322202054c1d7009219f4182825103fd029e0548013014d4e1e02a8412908f2174422c011108e21129c2c6e508d110c603f8430a707186c40f9381a57e2472218c3f90af61a9c2185221a42a47843f89220a6ff4dfc8ef87ef24354dfe3fc87ed23d14df61ea882ca6bf0764196824d04514d1e32f81e2a29f0fe49af40098012017402f806100b24d1a043c5270a6a1752004c05f00c200248dd800900c2016c88d8059021e021c044914ea6f70cf49b35373816a0ae4081514fa6d2223c1078bfc8aef06b40c4842b804a0412004d37300be016c8899373021e017c02c81ad26c24d8c0829359004a06242bb857b0ae63f9c2ea91bf238247143f68059035a043c08280250312151c9b9808900be016c0cb914f001210aa9bcc2db072d4dde2f584a4a6eb0b4c1a0491180aa059a424c39d07c1168642489110b4120b6403882ca6e71aac02c9354917f252c45f536387f24d8a9b8c5030ba910ae1fc91b922263f9c0d6810526b24d5421580150c7215dc2b98415082e17ac2ea536f84da0a6a439c97d10e525164bd8944a6db4dac49b490f8cfe015c20a40098a2e0024000890ea6d725f44445369835a04229b3c77b0fc14d961708368a6c715b421553618d3a4d529afc56d085d4d7628b8c8a932b05141cb488f835a2652426c84d111d243e2d08151921e25f44398150a6b7252c4885359816e041298dc5d50712067a43ed31b10f94d5e1fc842aa6ab0fe42165347a2ce0fe49a353538d461aac161534587f24d129a8c1e900594ce699c887ca69f1c84163534d896e4d2e429888290b3216443e480d900620324cac105004a061a47cc99511f14d26403822b0d4a1aa44165347a2ce457c9a2c6ab08594d0e3548228a6830764115533f828e061a99ec143030d4cee0de8bdca673263c48e533782c2056c01653358c961ea2999c26d058d4cc62f5853ca65f0fe4218532da63a186a995c3f90d5610c2994c1d90d5608aa74ed329106620bc74e53299dfe20c474d48f7931e23da43ac94b10e9250e4b38942a64f1dec3d353258bce1282991c97d11b54c863558228a63f2474484c98f1211214e42988f89147260c451485990b2247430d531da596247a98dc98f12fd2436493890ca633214448548dd91ba246c4465317874e4bea98ac8db12fa24da989c79507422042988c0ed12a14c3e35d81e123454c36459897513094c2e13682c2a6131a6c36846db84da1c4c0f5829c8db31b6431c86daa60f19143258740a60b18e431d8740a6031a843ee498d8e464c043ad898d131e253a4a9c85312a54c0e95f897ea6032014300872310314bfe1a4839105954bf60ed81dd072d4bee13682a0a573201439192b8a5f311942ea52f78d761d6a97ac01502094bce429886d023d4bc695e83dc90df234c08f885590aa21ba977c1e707560a6a976c39d073637ca975c8cd1163260c45852e987f60ff42ea52e7890a1752972c4ff0ab54b8e37b828aa5c30b4c96fc26d07560e5a96ec80306b21e541ee880f257b4b2c466495190060e8c37b8759129e254442c884f11ee260440985af25794b6e1ac8c48a5b319ec20b52c3910e1d264bd88908e8f1d1c3218748821703b4961410982120074085492b933223561ee885790ae2352457c857115d210e421892b0c6d4b5e96a881e932b25544ca52d5932a22ae4aa88aaa5a70ad44a788a9931e22a2968c14300594b3e281853ea59b1d6440989512597260c4c052c3900a4b0a964c193076e0f840d492c791964b164c7887ca587180c0c98723078a207c0d492c1932e22164938884a57f263c4c652bd8b6612e295dc3ab05394ae61dc8601103e4ade1f092b5931a263c46552b38bea17e46a252b189960f962fa861a87c70f941b783e28c3f064c2fc83b7034d187630f85af0c39) (ReplayFast.packedGroup 6 0x16fa461c9150b7d227e48b85be8a03240c2804381918a0e02425c8c3070109ae44f826a8023212c00854358cea50d2a75c64b0e2d53a634b806d095a1082a73c6a3085152660339498a8a301b4a28434787f20d1a19dc443067510b61fc842ca7f7075c9fd53d390124f4a0f1c66503c54f2e03693caa70b0fec9c253958c064e529c3c3f7270d4d8e03f9362a29f01fc8a7537380f24dca3c3c8090f0d09de0ed8276844f0764113422583b20892234c3fb08d108060eb820083ff075c0ff41fb83ae07ea0fec1d703f9088e0ec822288270fdc209441987ee1062375c80b0dd50b7e0ee82de8a1f0ff428741f983ae07e220ac3f7082910461fb8410a68701f49a1535f80fa4d7a994c0812651243e1fb890ea99b124420a543987220e341a0441f8d120fc4a1c841ea6d3140c2be42a582564da2105c68b03a25334105429f853e0e1c15254118e9e1b02a06c06903a251eca069410a9cb1a9c9aa54e380ea4d52a15c0412855538603a94df8d464d52a6ec3f90ad60d1aa38c67728e14b861e692e0a9af050ca6b54db85c2059aa6cc0730496518a44dc8c91135520611b9480a9af0cf40c654d588ca1292a69c3ed039921ee3bb8555064a21eaa68c015020d531e35094c6a7834f0436245378d42208c29b5469809610baa0cc237283121ee0ba87cb28d221eaa67c2370fde0264a66d3c10d8d4d0e0ec833d268515de038812b0aed4bd697a809ea86f50dc3624e73863e1554739546383b2518aa04c6a7281124164c18904a8570fbc32e942aa97b00dc04a543f87e252f229bd43f0fb514a629b8528a99707441568208880f0fbc20354c983a2082aa40c1d10d165202a27c1d129320ab4a2754c790461f6aa62c111012508ae03e81d9067a08aaa61c675264d530632d87f327fd4c860ec9320a97f00cc04a54bd8a96108aa5dc5310b51242e2ab85bf121625d448c5321865a4c82a5cc07b265d518e3549462a96f1b7c4118740a96b1b842ea493fa62a4ffa432c93f10c951b62ba946ca967226c31b88c9126551e603f94788a4b14942ea497d8dba24b63988637128e25f449654b18dde1e7aa07c069281d52be2f5853ea70717dc9c154ad8b2a32f2006c68d0dba1f2c4b2896d12fa2324496887b0c6e00340ba54ab8eca1b424a0c97d1281224618e8891013152a602580a49293259c4a4410d804a0432a53c04701492536398889b11922532a52c6711181258644d87a111922582a51c1ad0311514e09580a0918314c4a294877931e23041c0486190ee252c43054a18eca527e34e8ddaa93b1ddc3f487caa9371dec3ed548f8a96523aa4cc68f096a1082a47c3f1046a1a5ca47949786365142a4ac0470141524e0ec9320a9231f2ca34889a8a8b011c04f45418a82170c2a2547f80da51fa20bc3f7082d523ea218422a91b18ec3a2548b8b9e172c2be548987220b02a43c0450262027aa42c04502620282a41c69f049e5192a40c31b041551c61fb805128e151fea2694430133074404c547d8dba1c0aa3dc13d02e951e634e914e8c4f189c29685aca8ef06b4082547587e20c94a1294512887510c4745473835a4dfa46dc8db12fa217404a5471893a1052a37c49b09121752a36c5710ba951ae4be88db28650cee030944c866b0cd419d8396a8d323244b6497b92fa24b431b422983b208a24b1c97b12c5519e34e94658ce21b5a9e7c1d100be026634a93ce812f025c0008098a8c70cbc114546187de00dc203545f8dbe1d12a2ec76b0da1514e1fb9452a8b71dac369545984ea0e5aa2bc037286551560e88695064a082aa29c055082d51460e8869704154d7e34f935ea89f23a4a218208a89b0fc434985490845506618d87f505ce2244a0c544b8026008c33d852f082d512612f8bfca88f18b42d55445a646238aa21c91b11315106350882327ae50fe3258742a87b1964363543b8d421f94325874a8ac715a42b185d4a8731b1ca1bd3a7126950d638b864b0f4d50ce1f786670a2a101aa18c1ad03154ebe5db8bc70e462f3a2c2c3f9275d160e2c185c90b094d160409344a85f140c2c0542d8ef619ec32a542b8a2e101aa14c67b0a5e4ec296cc3f725b1509e1929418a84b1a4c2aa8422a8474ffc0309421927a0254431c91b10c510be03880a4868f1a9c03a842e868b0d141c58346a83f011409293e4a83b19bc36b541b8f4e0b5c38f541983a25042a0bc1d1063a08dc10593c10d91225644a886792ce219aa0ac0170026061aa09c013031150463458069041510a61fc8428a81f074409e831b041605d4a06c8972817252c43b442d80f610b218bc1ed02ca0c4e18b838506254c860409320a81315ac2144ddb8ce21b420c7c39d07320e6c6ed418b831e007c0c547b186ae1ec2a03c1d7009e07e2671c3b70bf24e323d8cc5706ba311a3d5c0ed01de338a38fc7b10c7a1eaa38dc71f0c761c6aa02c8030bc6030c9c986ff0516500e4c388a592aa2292a00c7950f323ac2453c8d7114d4ffe34486c6a7fb099c15a53fb8cfe0802294c5290ba925462678950a7f31dec3d453f58ef619ec3d453f3879a0cfa9f5d3eb27ea4fcc94653f7828606229f8c4cf27e14fd69f5923ca7e71fdc94d53f181de1c9c8a053ef899e138c26d8eeea7db4a44946874f251d4b5e15a880525ad24fe464893e83c7073c01d828303c54fae9f592930fea)) (q (ReplayFast.packedGroup 6 0x22bc47d490d921a265aaccc6a729c5565e4648988ab2b19f40fd5593930e23c423e5591853609c438a558f80a607e2ac6c1690f660d0aac5c20f0581458633981faa11f01fc9ab507d90da220a83cd16120fa01b40359078a0fb4584847806920f9458602e805f00c24582ac4cb2f164603cc58e52718cde19c493848dd8086554c46e9432a5a301dc96855878d2e0822a1fc14505bd064603c943e821b06b403b810d0321528e03b94a2812f025c04a43818d16017c25494c9059e0eec15a88ab0701561603d94de81e3146c07855838cfe25a2296c0790a59560634587f91179126e028849b082955fe02781fca6cb4d940f2557da88a4f2aab2c67f2ac955ee3b38ddaa9b719aca6d5579802607faabbc77f05bd55d603e832d045155ce029867d061607faab8ccaf097e3332ab7c051082555b633f8057083155ae05993848dcf1b9c13b5569806a0252a62c03100b65312ab3c1430606059a04bc009012d559602b84168acb15942af85d4aac712042ea415582aa0792a39c12728e5558615684a8a86f1a143a984ab286d51de03b9476aabf18ac2d255278ce225a2a7fc05529fd25a60288968a8ef04bca3b49018492549a42fc90110bd557618181feaab702049b0555385ca554aaacc66f0da1555e03f9360aaab19ac20255538cd20792aa8c68f0062045c25593bcaa9f118c375487585a60d0a0aac87502a9553603d9360aa971a4402f8115055a024c5c4820891c301f4a9340918d1e018401884ab022e10844708090aa9304dc05355478256029aaa2c62b0b5550dea1b8420aa87101498a86c4aa831da427c553f8ee21b629b6c043086e07949b693feaa7b0b4c1e68342aa7717042c055398c724d52a9bc049014954d631c81fcaa670eac97d553181b6128aa97c0730149237e33981fc909b010c335952f05c6237c42681e4aa5f145c203552d897e2cbaa95c045014152ae34c94aaaa53012405055278d3e19cc114822703fe4b840fe55258cfe07faa91c38d0541548633f81fc8b434dec2a585a111cd547e03a9360aa3b4dac0f2551b8092027a445c06f014121d643a888aaa3300940b354db8086101c0f2851129b512a634582390411128e25185c5095150964119424a9831c443b9493f8cba24fc07a543f857e505e35293408a5b0afca0b45258a5a14929bdc06b287d23fe354937a91fb06f45f64295852a1b8ca6044e7807a11c427348e58c32227c48f44e789ce23fc47e9323274e2392a8bc2d3061954563548226aa270654189551185b64f4aa87c2750ca953be2a687ca8a7314e420c54e98dce53060588276a91f2cc42c68b38a9034c5436053bf99aa1644662539b88de4e6a272d3cb277e1392a3ac3d1072d513e038809ea36301c49fb4c8d8d464cba4ebc069290123ae2f2853c90cf164459945a9863e15346334039a21e523c01c80732656467ca77919c82bb05740a6416d8cb61fd436340f5807a51d201cd10f291e467ca77803881e3199c2034039807253ec8ce4039a21e523ca27919f29fa5304053813110ce4574053810f233a4644646854b13ae0fc403191b129d203d447188eb02e205b444d820d01e243a48d08845007200f42d4914d0a62466aa60d4fd291e513c8cf886722ba018c11691a3233a46449a394c129d224cc8d38319274e46ac49a86a126ce46a44aa9447234154368d0854d2355542e02595098ce21052a47d447291d46c634586972361523e8cf94fd291d541e34d86d6aa0b0b540a655039c6a05c470c5423849e01cc05146cba8464662364c4ad0a963b1a318c6cb0c621b22a80c9350d8153fe29c92d8a9fb01d49ab53c58fde4f12a7dc075280953e630881b6a9ef119405d54f59fba175297fc3cd25fd53ce1c88348a9e3004444c48e5880a18c42104867895a467207ac06729d2239443380f5015643a2a77c4ad191153b62c88c8ca9af4b140d354cf8d121082a66c65d0d89513ea23944ea9834f2ca4bd44328a1513e8cf807126ae513c8cf948fa33a10ec8d0547588e24e6aa27d35719124674256910ea85b10542a1542b818a00b2a12d307298d444618c87e4912b12b4255911081ef03dc44a8208a847468c11b9190a82f1a94113494d8dba2532a02c69d265d4f5635493d4a78b1a2ca0b5393888a508a9c5c80327154d2634594cea68f1a3ca27531380da523a971c3a32809223e03b888e931f07649a44983901617524bac3a325c525a61fb94cc92cf01f4a6b4955888253024a5c3f7285924ce036947492630fc4a12492f80da525a3d8c3d90f61249e3f393c4924b073c9a3491b90064e4a48cc1c92675068e0c981a28353064c0d44815900620520f2c1cf03c9100e1f7840288130fbc20441ab832606aa0d3c193034d06960c981a4841b0744106442387e2108a104c1d10411081e0e882069037201440d4821900a208240ec805103920664028818922f200c989481190062042212c3f10849204e4018812903f201440f48d7889a50aa45dc8d7117521c646b887091e7249c49248c9924e23ca135c8c904d5140648d85008023246c00848e9923623a243cc91b10f123c64aa88f090db255443648b392ea22ca44ec9751139227e4c1889e9097260c42548ef930623ba461c98f118522d64c788b4922b252c4b4490192ce240231bc9330c6d240e4988636918b24bc31b45bf9232) (q (ReplayFast.packedGroup 6 0x166ca76450187ea1402135c1d304d55bee30296faab3f0efcacf555580865552ac3c06d2b0d49c6336927081a717840695457889e515a078c04101e120561d1881491ff15bc47f540987f25022498c06b12614b761ce92dca55b4ab43f387ef0fda4922b6ac6792da9051617d81448a7319ec29c552180ae5482995c08126554fee02b93faae1b0f1496292bf2e195c3eaff938125615c3630296fb034e1ecc0b48580ae170f5439f821326155c262ed84d70c35588eb118284ae0f243ca38829aae0b0854037825cae075adc33c81ff2e0305840cf56ff93165bf642b8848adf70f1440e54d782d2535ab7cc20f27e5567e2fe959eadef0e6c1ed5659882217bcb2c56f58c0a4b1495f81a7063e2072b79c5f70c315bc603782c4addf09b440383d50e764b7cb76c2d52b895bae1d580d725c2171c0cf4f8b9f1617529c4d389034d5ba61c6838305390d461a883e2a0fb06a483e8120adcf17e4402861b2706247439092c527be039c0d456e58c325b8e9c0881ca5cb162c972558b879a562ab70c391070a079c14e55c585860b1c05795c4ab570eacad5830eadbf0e74ad456dd8e220a82b6dc0550a5257dab6cc61303995b5e186815927a153e61eb94f8adab013c14c8200aaef121c24c85d4a72719d4b4e458d806e197434480952726217442d9323274e101c2c6969e836706cc1ea8108a69b180c9a681a4828b0514abb44a980be12a2a40c65d28ae1fcca4054dba6464daca6d453980aa14e2a08c65928215b4e021866b080d5b462b587dead9f1a8c3a056cd8c5220dab65c6870fce1b1ab64c2e903c95b1e0099354a7834f04104420b8636082ab62c48f0e294d1e0369346a747010c33593a2a79b008c9e656c3824e4dfa9dec4ab27795b0632e8404a65b4cb440956bfa63a204ab5ec48f121d5aee3b596b987da20e2b5bc04f0cf20a640fe55038d365192681c2ad096a540c68141558cd20ba40aa56b5a5864e8a210c43908415ace09980a3808a028a07bc2ad0d2212bc07b56b18c0a06a2b57c10f02115ab632c82390d895aae360931501e95aa69ca96a7a58e0f7ab52c8a511a1554621f9550a627110c98956a380925a6ab50c58129f95a4e33b804b2d254cd699a8716a77b1a3c9de42c980a60b22a5bc7610d4252da04bc031012d5a7e0308422ad3b1b7c9e1569b826e0282b4cc6870fda1b1ab4bc1f305355a5633b9693891e1052b48c06104760252b47c23501295a363b58718ad1719b4b44c76b0e2d516e336945aad0f190c38e5685863a3612a2ec66d28b95a0e02e808ead031774b3fc5f92ca521964328092a8f70174a3d567d8ad60d0ab3dcb89012559e61db83deacef0844109932eaceb16542cb8ba6ace71c1c3868654ace319dc33a853aabdf1774af7566f916e233ab36c80b0dca1752b35c1db03b20b02b34c17b030200b2b33c5830b0e140c2d642c986160b22b32c273058d598e2fb959b2702186296bc26701de4b5ab30c6450c721eb296bc3c30e5e4b5aacdc3bf2b35597e07684cd03524ce430e565d8c3a596e08f887190e224a2b2cc67b29fe105cb2bc0df033d59562e785cb0b01594e0d4828fa6721862144c28f06e60a22b28d263219a10e493a564f8866112c855564d841e0b12b25cb89299146d6ab585d483570f140d55197a11246d411c9196ac9301ec2c342c98cfa0802162c2c9071a0b1248dc5db2b82246ab21d64304b1591e1078344ac8b50e416156438ce60802143c79507461bdc4078985130e22cc4528286ac834ad440e4ed58f2a1e6476a563fa3ce56548cc563d83be0a12b1dc6a9044958e62ee8916ac6f099c97156358a160532b16c605078a1f1cb16563380f2088a457c3c50c0a207a178c39f03c20d6c17842b5856a22bc25c56318bc6204a9eec8050f760b3c9ee881cac5f1e0ca1f562d82e220840d5d2c103554d3e073934eac57589c15a56298cf207eab13c8851159589623e85b90c290a1e0f082872c470dfc1765621841e0b0ab0fc38707060e1410782c32c3b208c1a0561b859e0d3c176561991520ad2b0bc5d90b2e1852b0ac14f0a3d566e2fb959aac27099c14548158dfe178c40a56118bc6246ab07c45d08f9583627f858d0ab5582e10d93f2ac131f3c3ea96078e1e1c2432a5605877257662fe95d8ac070ee440e55db8c02576a069c3a10f3a2042063c0d3018d580613683d5058d57fe30183c52bb5031e063802cabfb079c12c55fb85a60c42afcc5cb094957de33b8416abeb4bc440855f3842a0cfaaf8c6052b3957be1ee95eda57a204aaf5c5cf09494f6e9ed881cabd3117423b55e784060c9a986c3a1261a2042194c3bd0bfe05c43de81ab065222dc44055e58d4a0892af1c73b07aa0b0c03c82c6abc34afc40f55df84624702aeec85712f1576e391881eabb31ee440e55d78c0603cc0d555d58536574e33c81feaba31aec3ae55cf83ce0c3aae6c9530eb5572e281857eab93081419355c788ba12e2ae2c0790059570e26d938aab8326244798614ab7f1c4406d82a0ab7b4d2c25c55bb8b221872adcc3c5103a56de96081a8ab6b1a9c21455b38c021174ad655b18e5e207a986d30d05dd56be4c892cb122d56b640f88f9097156ae1c8829cab5317843c98810ab4f16e423e55a58c025672ad1d30310215686483851cab3f1f1c40e559d877e566e3dd881c915f) (ReplayFast.packedGroup 6 0x60f60398228b0772a9439a87392e222024bc95839875606540659797061960de3938424b06743d484e8111223d602690c92150e9e485abc8c26304b64f8603993e0a82f01cca0b57158e4a5dccb77d2c1115d57ce0bf95f28ebf0f643af4ef787aa602273ed72f13152a9e08781cc8ebf21043af8cd0954b1c3cb8a475f9dee09b41d5983303ce0a7437692ef01c61d7c1ce97c3154a0ee41ef88cb119a4afc96588130b5e178c40e8e7d0f763c02552cef730661d7cbe1826d25de037407183ab03ce0a74b838aa507660e749789790954b2a9c55296ef1d255e461d5829d0dda5e4440785ed02c61e242a185410a0616aac19cef7021e60cabc8c29b053a038c3769791102560d606e829ab06709b4c1987e325c160ce0e69831907660be1e9873b2f525e1a77bcef719a160863979820b057060c1a15829a5de0e441864ef7b05260ac1ce8ef71316215c4248c3a9def0d8c1d581e705a60c340b195cf0f12204440785e30bc21bb477b982d81c66032c15d7c31c3a60a41ce83df119a4b2c1ce8ccf2dbe32e42f6972502c6327c2f1881310221bb43c49726ae9b17b4ba65829af72608e1f18c3b30463012c13c765213d608e468886d304554063e087c510865402c12c0130445608e647808d195a03bc2648120b04303bc15b475f879a09b41d581e706c6083c14e930b0ebe096ac0fc047061960760468c8e92bf257c3d041918c220f5c0c8581b85aa050c1865819873a2042c0bc7d710595ee6bdc8cceb02b16f440e581399f25dcc6eb5719ae320e5ac08c2ab1035603e383954eafaf5f5c142571f87565c7c186580d83ce0a7ac05c73f26f9602639f873d2f25601e388829ead4b5a941425805899e5d4407692f28b77042488b4321a58a03ac19085bb0351600e0f6830caf530f5439f82c30d525d3a0c8d7a903225d3ac00c3d70c225794bd4974eafff1c843d9974eab631804ad857fd9a4256746af56ed876e5d420abc38b07225bb20a9c1570006054abfdd6fb2ff34b040d3558dadf656340d357f78b86173c25357f583ba5e5abf9c21d26155fb61dc97eca69f22bc9a796b0abf31704afc57f1901609c41cb432183264b14454832110ed5fbeacf8d52af6717bc2f697b2aee71814bb957ed92fe262cbf5d6f511a95e36071978cafd30eac1cb830d03e64f42979d2f311055f9e264841d096d5f96037825885570dfc1558326afc70f040d457e1a596204abefc2d525bd5e8608097a0afbb1f5c1a157dbac22565eacb97b6acaf057cb2b57d9a22e58cc8db57d783be0c32b9ec0eb07825cf2beac079020d5f4e2558eeeafa314fcbe7c78910215f360b187a6af971c3cbb25795af5a19543d385ed25d15c661d582912e3146d637582a30b8a5e520cdc19b01c646d2be4c07d044d5f1e3d38310af8b05640af802caf87333c1a98c68af830e4416157bfa58e0f820fbc15f03ee0c32bdec78927cf0eb49f357bba58e06a2bdcc35d18095ede2f186ff2e8d5ed61da83b71a0d5ece78096df1ded5ec636f829caf5f0eac1c882f705355eb61d5830f062207d40cb97aba5d21952bd4c22b131e01e4a7c548d8c7252320c8c191131e01f40db57a784ca0e5abd2ccc302e22fa2bd1c391070e0c3abd0c0ff00595e7e2f08cb8af3b0c3c188805303f95e6e37b920caf331bdc6fb579785aa00b2ae6d5cd11a15e5617b819eaf270eac96f92fd05ae1952bc8c5e30bc23bdab15d395078258aa190c2af0642068ab78c0732de15e3e96281a8af1b17bc0cf578b817a067aba4c7d52e915e26108810105895e1e1619779058d5e161d682d32a1d5e0e231846504ed543e1ea88070faa1f3c97e950f072d5e0673f80ed1a415dfe1db83b31a4138761da8e1caefb5decb9883e31e023bdc46692cb2dbd5dee1ce8e0d1bbe38041d992f12dbd5de603c8228aeef079c12e4e1d87663872bbac2d7072d5dce07581a8aee318f431c87e0aedf5c7c18a576d8bda067abb5c39725fa09c432a576980fa263abb3d7631c6e03b4683576583ea0a7abb1c0eb01de3502bb0d2e927a11eae3d58dbaaebf1e24baec1632e4d5d6e49a93a7293110660288418aeb300940c647818f021952babc06f29f15d5605e8122aea701cc111575181da180c0d442f385e60e5aba7c61107ae20b2ba6c163033d5d2e39f8654ae931f3c32a57478186583e261960eae371bfcb8d57458186047aba1c2712a9d5d060ca84a6ae7f0ecc978573d8bfe06a2b9dd2c52e730edc0d45737875e038c15057358e7a553ab99c3af01c64beab98c39d2c224b8c4c583792e5f215c1f0572d879e0e5ab95c1e72dc20c32b94c1710bfe069ab93c3ab03ce5b8418a57258756058c071819eac631bd4b185723832a128ab90c2d32b9d5c7e1c882a2ae3b0bdc151571b81860a2ab8cc19506195c5e0f38262ae2b0eac0fa971384da0a72b88c7350e721952273c43309cd4e0e4029382ae0717b4b81458d886e1632a40c45929014d76227935c81ef019407b56ad8d165ab2af7c39d2bdd597e2fa965ead1f017cb47569188865a42a1bc43d286d4db6335936c927f10f449f48e184922382b2cc67b2cb14b962f992e4a8231a14a0856cb8cb65b2ab64c6692d9110860308420a5af180496b568380665a0a143c35b050d56e630295b8ab0308dcac055cf8756573a048c43f0121558602f9560a9db)))) (q (q (ReplayFast.packedGroup 6 0x40c1d182671c02358c7a88f1f272a21fc45192cb2b523cd4beb974c9c03099c96b8e011a814236c148c3a9c0303ac8464103a1220b4c1d68165021e33e47088e0d302603ac894958d1106444c101897f115601e4157810306e65d34ad48e00ab1b18141e2958cb0c725fcad4558da58a4afcac64ec9861a19f418844d5898613547645861a5ae32b2c2ec3c301de1cbc30084c308ba0ad2bebc3ad017a0654beb57b990925ee446555f3879e57cabd6c2d327cd5cb6169972c9e3b099cbd64d619ac23d3413380eb2f5a3c72c29c30f0cf25e72c25c3a32b5120864cb8820b077096c1318073268160e6bc18396b057448c141910eb053334c6678c6917d21eec07595b8b04f0ee41f0581187764afc45a981110ed608630781b6b03f0b4cc15581d88de5552c07c1651841600635c875cae370e8c40a94032e355fee3078183036d5fa696b8f1cafb31a9c3ee57b9a57e56c46fd57ad8e4e58aa423c84701294236894977304064232889c2d322525dcc10188831156444ab13c23d238142461e083c31ac54236b1382aea1034234840823d21215e9e399980eaecf17442e3853caec70f0c9629772aec3184497457578d3261aab93c0ef023d57c61fe83f70a854e262ff9388abbf57c48d195df213d57c6af88239047e4642b8cc1b102fe05e4bb055b3898656caad6c6012b5924e64a18938addf01bc03982c0adaf0e4417c829cad5f5ee463e55f1a10608cc8455513875607ccc1a54c38c8e19343a05397b04231a29c9c69f0da54b5600e8222a25318141e282d3068229f4886c7b302d25fea871c3d3154d294639088ae8ebf1ee4adc41658ebe31f41f4984b07da29440ec816504da438c0f392ef042227e4c1c50e382ca29440ec910d043a4b844038837154a27e4871510d82ca043c0dd8a510756524c5f491290c72190c35486a5043e4f7c073888f26fe5d3496a88310b5a160c66995b9221a3a1674887b91d094b561d592fb106e1c54403978d2f5e4b7a894c1d904da0eac1149787004660ec41b88071dee18f40fa829d05364e4ca89510d877a5ac444289972be2333a871d2e11012202c32a4d97886e4302528c3ed02ca06ec13682c12616043c6cb8a5100460084c1d810f02ca4c2c13682c11b2e294401183ab106e201c77b81f5053a0a6c33a951294a3294413683ab100e04149bf8029053607d477b4d97a616205c5878837146628d4c1d4b0f878a5bba53ec2d3067d294641b8b11161e60ea0b2c75f02ca31f23d5c0712ead14de0ca972682cb0fb43af8c7d19a20eac29b816503ce06ec3d582d3042a573c1868789309e06540b1819702b24bbc14f839527a21bb4a618a7d146a4ba457d834301d617c42f08169034a21f440647ab83ce0eac3d582630d3e2944ae7830d032a0a7c3b5955894a3079c3d582630d3e0e44b7092ef0ed60654aac83128f57079c0ec83ab00e660a49a0864730724bbc1c896d682cb14dc1d5810f02ca4e5c6cb82d32fe21eac34f9129044e4f3403c88092e321b4c3b89767104b41bc871811722391eae0b285371876043c9cb8d9705a61eac03c807d06862094bb18a508f57043c1d593971b2e0b4c11386a906861eac6df839726e644323d5c16904061eac67483c10346220c45596af22273e5cbd382ae9b2f080c112963b044658cc34f807d1876365cbb19112a2530eacc30510daece29468378a51222d36fe7b38fff048240226cbcd970f564434bec831f2251059661d85370406059434f822700f201f46df5121a0de41a4089909a82cb14dc89082d3040605941a186a9044e01e46dfd4f919a632b41e192d482cb043c29b939707564484169807d067a06b40bc82270c8a191c31c8dbf2fd20e5c9e881f302ca5e563d3830e9b7f3d9c7ff90111f2e402407782410fde36faba9d81d18094e5e0399862a243080c11297532c66600434f8c3b30ba614c889d06f2fb2294612091208a6f14dc0f3825b03ce0eac52895cf061a19bc0ca8163053e1e9c3b586450da129461c896e125de19b43b580e30e2a190c3684a4f80e2061a2bcc6cd0ca914de61d810f30ca0b4c19f981f06820eac0dd8825149e5c642bc8077030a444c29b9095272e04448764537b0e2294429b5113a116444c08890ea94a308d411b982730e1293ec378ffe8af30eac16997f1309e4bf4b8c83972e9a293c3e887d902fa15e49e8863f2f29293e1d5818927ee606c18881f5264d20961d582d32fe21ecc5288a4f0f5633a4adc8dd1100e5d243ea87cf104a5c640fa986d2f5961c611a906f055a428ac37cfe7046a3d9ac36c675053d61ae34d882cb0cb30ec6349865180961a63dd95b8b0cf08141aa91b6b0cb0814c1091b6b0c70eac2a29487013e07cc1868391053560a60f383ab008e0114c1457258bda5c92c30c1f50cde0c3ac2fc3970ba602eac2ecd7d1b2e37446dd83bb25a9616e34d87dcb0b3143c2ea57f98bfe0f14acf81712ff15c561e09714b0af0f0caec585585ee0e5ac29c0ef195960861aa8cceb03f0eac038981f013d4b56c1092d52b6161462e581b6b03f07ccc0f584f875607cc0af830cb0730374c1c584d80e20632c25c75f18f961264368120b08f011414d5845a22e4dcc1cb5397a22e0e5c03b9396addf09b4160930b01ce1c84b7796b0ab5707d4ad55843802e0632c20c21d058560fe16382c10d4a) (ReplayFast.packedGroup 6 0x65c0ca802d04e6599405b8f53072e1e9c33a866f0cf62c262538dbf1b765f6c6dc4b079ba25634674487d8cf2402a3abc21b2c1601dc16242fb85a618fc51a8b112f725e72146ccd103760a34c0782fb0e422c1a17dc2fb02060f241d6828d106e201c97e87570bda5d340b193e71c3a57c40ab4757b01e06ec66783a317d231a465c95a912fe4b149b88cac85f7040c1e483ad051a20dc40392fd0376059417d872127d21cf4414873f301e1d5c2f687a50f465eaa3abcb0907461e24a1a887d0dee203c8f19227130e1fbc4a9875690fb3a3c6ae8f2f1e3256a443e937096133d2c6af93111e352c1e5f48ccd262232b217dc10307920eb414681bb021e603c17d8391058e0b0c03c8b0726fe5d32583c10307220b1c07382f902ca50d4a0d86390cde5e1c13180850746333c6668cb90dee56a4911921d130e1d4cc2442fbb01e1e2408183c9075a0a3441b880725fa06ec0b29459072e09941398b0705f61c5c584974d017a33344bac3a30dee25d4a01880e96131e9c584877b1a43183441642fb8c7e0bea584c18b18d22fa46668cc30dee05c48b74b0789aa50d458391e30dee3332583d397180913561d6974d02c6380217dcae1075a3b2433e81592fca00b2146c103079206ec0b2810f0e9a20c461089f9051a0bec39087610ed21d946908e7f193e424426a81dd05ae4f5cb8891210cae30149cb91e723d247848ee91e30fce1bc47a88b0716123c6c264950089ab06ec1d6883102060f240b28c2105f639fc64f90910ed21d849f38311061e439c0ca81ef082e128a17dc1bb075a20c44fc81651842040c1e4810f09aa07741c882d7058e0b0c03c82fb042604149bf9359002a5d3473f8c9f0bde59cc25284a70ee255949cf4e7f87465844bed897f1cfe61ac6a042fb85863014bc393970d3e1aa417d44d5875a20c44fc81651842040c1e493e728b20c44187815f02b206540eb90e703de6184139802d04220b1403782610ed61dc420b84a3193e030c37f84d52211439e18781652f3a301446f863d0c724e5c3ee82fba3ce47a48f087e7199d0a360dd83ad106227e40b28c210746040c1e4810f0f120a3439087390e6a348417d974d0f4a1e8cb8893cd26fe59aa690ce931a425e0445783c50c0a56da17dcbe930d64e62146c1bb075a20c40b28c2102060f24087828d07220b5c17d82f9058e0b0cbcf8079267e521c10987dd2a9e5fbcba6941b0cea43fc8739829244d5fbe16382c300f24dfaaa7c391058e0b0c03c82d503ba27e437686ff193e17bc848954f02ae5ff2a43c2c7058601e46029787272e1a7c876919923c2521c164c23f21290a360dd83ad13f2059461081030792043ca2c97ef15c20a340b18159032e065416497e5308a619432986410f4d61961d69459005a09cc1cb98610cea402ac22c9f90dda1bfc64f97fd004e0414b3557fd805a09cc23298610cf6129abf2c2112fca0b12bf7c16503760eb461081030792043c60293971ffe0e5c13292e3193e42446b18195059243b48cc828323c61dbc3b591dd23c2044c1199845236d358e1868ec903f90a361d6816518425e7c18681df03ae3b2408183c928b21e241d198611ac60994407940305195e7e05e80c3033e17bc64f4d6382060f241d694591d920c340eb986104e60e54570878902ca06ec4188c210746043c37686ff193e17bc0cf98650caa1e8c6b1939992fe5e7c4084d638efa1dec0eb810f257e5fbc0168105029a0b140b488e10ee612149cc85f130da5ff46b1586da58a61acbc081a4afdf4afc0878211058a223c03d85ad0b0661b46b197ef1a4161b6634986ba58a4dc45288f1eb0cb1b3410982c504c201bc9bf5861875a3d4c16182130ca960a618f8c68b047084c162545990165162c09c837100e208c1cb980385760d02bf4c2b927e55f7607684cf25e64dc2988c4cf26215f5e321871694a34afc5288805077a064c96292bf2d620c8c073887704ca0b1a0bcc17f02f200b2bdcc20f22515dd6b7c81ad2c994dc61de975086470efc30296fb0646069a890c7652e2207bc9cf4f5390125dd270ec04d009e0c4a114c2c705821a9411446e78bd64dc205ac0b50dcd20968908825022204548794103820638741b1834b30463d4ab2bc0bd2e993d4e7a981bb18f938766688f5303763872b09c78b1085534e1d6911302be01140cf51138f560282848c5ef075a595a70ec10306960eb461d8c7d199e323c1ce8e1d07b6233446892cb10da5b7c65c974d017a32b407784c9023d42362a280a3033d3d4e081810f29a53cd61eb81832fb93586486855695c30eb40af980291434ad4190c39b07c1040e570884102ca2b8461d81bb0206358470741038376040c1e58ae11876603c1d1826710060eb45f48ccd199e1bdc19088a112fe584cad480bd2e9a32e2190c3c101d6064c962832110ee5cf40d18c69059a330c0b497dc95c3334461d81031062603c13383a310060eb4570974d02c602f463e8849076a232c46688a325965f5c14282cd03be21dc2db97cf06252b8663e8849119a4b2c65c96df199d040e61d81031ea60594bf48e0e8207040c6694adf95be2b840164103987661840814e11a5d217bc5704e019d9255fc18641039876059470883c3020606ecbdc8de48207043c0e6816507d2423461d90910206383c7008f528207424416983e9075a)) (q (ReplayFast.packedGroup 6 0xb6c1a05435841e0f34587541b859e0bb2a01c20f079a4c2a4bac3b912e90b7640482dd072d4fa696292bf1cfd4f761cc934ea7af0e84b18539f8f2225ea49cc9390e050dfe0eb81d904b50ac61bf82cd05614e6622e84c309714e5e0f480e1053d3a6e74d88caa69f0ee499ac35907bd4c4646592bf2bb14b8e3dd92e290df21bc1f152e3877e0d3c16781930c0a5becadc93dd1326039c13288b72bce0b028f2c77b0fb91e5e1e898168f1b1e343cb8636a2531a7432a51218026041a884c3cf2ff543fe107958b058a0bee1c882faa1cf0f34107836521ce22144cb96fb115e1ecc3909644a1cf0d941e28605111a069c07381691e873d0cac550e3834a05a4b2396f910465f027a1c3912df10af61d996f6816b0af405a4ebda3ce3af48f142b18682080c1584f2f8f66579a75ec67526693a4e14d86791d253a9619982c09d3b013c33981fe9d374b144464e93809207fa15bd2c5257e56341c88e7e85670adc1bc82b29d1f19cc14f4e8587660f7a73fc3c5269d38761de97289c2318e43d44de592fe245a6efc0572a49374633787a89b87005c00f809e809b013c026830c9b7336e47428e929b7336e47a887bd1e8536e63dd87c71e7d357692087e724792c2e1dc95da96131cf4ba54b07946a610c0724ab9a276441408890ca94cf0c44029830e946b007400980e4931b18141e281a691bf12f424f48bb878a5bd2446c3c52d61205e3dd898c8a8b17ac25385cf0a850c5e6678cb90b32323a146d415014107debe18c7c82cb50549d0415fae9e0cc4a7c41578dfe3bfa081c273019a53da074c27d101d022605e81f68023057c00883632ea60222045c817107502260af801106c20d8c08781cd02060224420873b2e9e0cbc19887d50fae0b14080932f014e511c83d9099213a152c661408982be00441b0883a8023334418b815f051a0dac1168103021e07341e9834b02ca21043f1883b0e761844bc48c7d07c6233446888a3259621b461097311c220594610839d075a4bf408182e113e627dc6678cad193e323cb6f9091011602242648cb92e9a02f40668157023e00b41cb80e902760994008828b050a223437e81e4862f3344087828d039a20ec08188410e765d3c30883d3075a1f8c97e815f069631f41f188cd11a24b2c43685452e623844bd994d3214632b445d9091062e53e48378431096a426245dc10f09ea3af4264909a8a8b0f8c468886d075a0594bbd8dfb1bda5d342649754862f0eb407397a102320564bc5428d87da057a0fbc14f033d065e39080e7058905fe32586430fc1057e668828d062e040c1e682d3075a059408781cd02be1e2441d88070c220e5c132817f14ce5c6c708417f821e07346108841079a057c2a283ad05a605fc39d97752e9e1354a8781f71ab9057e2a282d302fe0f341d6831102be05640cb8195117618fcbce96f9035a06c4ac5839525d122ee01697a104e6617a2a2c3cd03b259ac0d68a7c82ff05fcb054317862e0a34420431799a2237c16a82d707221d342a2828d0206059408781cd146a1cec308982f2f52578cba782c705864d143d987e101fe06b41018b0711761e246108ab92f865df4b98831715bd2ae675297db1d3922ee0818b07059a059455c97c311752c1e16a839303ba11ac8488e112f4122ee087977d09ea140c2bf858911765cc48f291db2fa6477245dcddf1c1a0ecc19387fb117625e255cc2d503ba379455c8ea52f42424474d959710292c1635487e091bf151414683ad0206043c51a88070e764bf41cb8273039a184446f831102be05640cb92e92f4200b4a7c8afb80fa0b1246fc1030e765d3c30883ad100e0e5c13992fd02ca1dec46f863f0c723b243f0815f02b259a4bd081b691bf1dec3088807075a043c3d385ed09aa534c97488df2eae1aa41304a35851a20ea4bac92b103d237ea2c89f50ca9151614690e302050a361468cd085f7208cc01428d82060eb41e4828d05a651640b2897527ce0c44187815f02b2075c17d8837100e0e5c1398545005a086cb0e87568a8b18fc5338b0516162bec38b86f70f26489217dc3ad05a60c3c0eb8311032a065c0ac815f27ce040c1e481bb02ca20c417d980f11be1da43b28545041e5be40f7834104c25c443e891b08a8b0e8c0878b07146a1514a27960a946b20946df82bd072d237e169830f03ae043c3ab8dd1005a027cc29952111be09ccb3280b716120e5a4bac28d05a6040c1e483ad12ea604c08183ad07920a344ba8db905a651640dd816510621da43b28a351b865c443d393c303ae096c26a4dc3b01e0b4c1d681031d9219f43d2815f032a370c107825a9b870e8c1698103021e2c1c6e1821b057e027c4124dc394fa513caef4db985a61decc018f52960f37346e18b0730c525d63c4828d05a6040c1e483ad037605946dc8837100e0e5c1328e1d0ca218fc5338b050f4e595c4ba4e1d875a0b4c41b8807072e09cc1328b110eae043c08282c5041e1354a1a8c2125c635748488eff27de13dcbcd4db982060f24588828d037605944188a351b712c460ed81d9058528d616986510c7e28d458887a72252083c26a4db982060a341698757079206ec0b2810f1ba213546dc4dd1841e59341618273020936e60dd810307920a34c0782d30eae05940878d5d002a424408282c704ca4b8c64f4d5d875a043c6b1809f02b2) (q (ReplayFast.packedGroup 6 0x1c5440594b49d373a6c1f156f3873a5bccb72891f12524b2c42b98e9b0321fac1ef58e792e66062236c5970f26178c40184ff0be6585c48e891f120a4b2c28e8811101a0dd423688c2b1cb1d644a98922b1c71ee494a58e18d3a10a2c6fd8a72b7563761e295d8a66b0e6499a58db8be6164430c455d8f721572abcc3c32dc9089611282230c7255e2c6cc76f2d991636030858cad2300d4b48573584ea5cd2ad8c3c32b615b2601f96c8b1af00d48cf438184720e02b73c3c52dcd571658895c4ac470e7cb11487b80da21ea996c5dd265963561d697c52fea0c52c69d215213a08e48df58d197e2598c5ed55ab8cde56aac67c3c3143957862fb95e10c316336c4b9853319742e422490d4b1934a4c936844b21b152b62cd94acb18f0c3ca7f830ca23f447c90cd219237d63161d18810b187426c11891bcb13f19c4c4f4d5b8bee17e42f98d5ab18347b484d843923f55fee07597fab17f0b5c3d18786b0d761ac5a157e381d65f8ac5ed8610dad62ee29c97a2b17301fc9975475a8ea186ac5bc6ab0ca962d666e859b192d106624e8418a15742a421b90aaa46b48bc21c9234b167485484e824123bd5dbebb78412b163625cc4cd0b931324352c0bd817132d5b8eb71861aabc3578448e531f8c324c7c2ac58af8bee580ac56c05f278962ae2fb83b9271d62a630e98a788fe0f8ac4ec1d731396296aef82f320123d9cc51c2391fcd34ce1dc93829a2f34bc68b96631a655e1e1c882d32f0d5d361d6974cb0eb61d4595415d8a0e0572c50c45124c1627e0288416b12f625c934843924fd62760ed829cb137625c85c9899886e430ac4bc44508a2495a580c5dd0bb22c02c13c39d304d5f1e1d697c52fea5f1ac4ac3c52cfd3b0626f84d91d76165c7605893a13608d48de58918d9a4d02c47c4d909be321ac46c66f0ce60c3a9edc671082d3ac62ee85d91d610cae9ed832ab1174b1c1905889877239f2c43ccbf0b163322c42d31d10215dbe02b976eb107620c2c885971a95620e6a7858b1aad62061e183bf1a015b5e1d596d6b0ff176cb31587d87da20eab72c5f72dc961ee18e87ef1b31616616a839305ae6162c3cc3ad2fea0c4418781d72f8961de2f7849eb0c3075cc3058758b362ce2c39c0d5005961c616983d1067d057616a815cad0f18e4b43586f876e0f82c36d343058961ae5b88e1d16ed61963d2830eb0c700ac32a576b8bba176c5d8486790ce2ce26d0c3ab2ed535ce6b98da0b0c3076412c5853a4e64a3422290cab0930f4441657e58cee104220cc6770831521e1e887cf290d5eee03a951aa8eb4ce40d3428f8bf20a3c0d351c7876e5eea8d6d74910590bf6bf285910b2e32da179c2fd05e5465640382d328e9421e2f98618a10b06b40a65081a10e464c8428233047e42028c9d087048208dc8405085a10a08e48c95087a10e4654117823b210146568e382312161421e8d69195046a421ac22cbfd0b363022bb7c3ab00a20154bb7571f86d65c7abf2ccc70b1632f28e0d7e5236e4704120908aafcb5f9484f823721295f9611c823523c13ad6bf28eb50b2e3ab2c21c5dd0bb634eac1ac39b073a29b2c14c3ad2f2f4bf4bcb8396b02f23cc30d5675a57a0f8a5d0d675177a166c5d05219855a4862c0ac6450c721e9abcac1d703ba5e52c09cbed0b2e2f9273ec39d1cfa6062c08c3912f715e5632986412f29603eb6f839d25e143d690b90f505064682c01c5f9076e600630d933903515ff6b5381a8aff70f04b3f4a2b9456286cb088a3e9c4f137c26c8e26ab930eecae44ef98bba176c2ec8ef8afcb16442c58eaeafa7035c0e657c7833e00b42e1814caf8731e42cb8c80af8330942c88c1eaca717e41db9652a9db53b4663858f19255ee6188877b2f673b24be3496f91e618722abc96f1212155abaccb3906a62c9a5b7c39b073a2dba87ec5f30aad42be89690af022243f26d2c01d2eb135ce6d283a31ae536866d18da12b52369273fd2bf258a09b41e68e7e89a7134cc00492b877224acaec57a5af6606da964d5212c52501c2515143af4a31a2799c39d259139a633e87a89cc339847998e689cc31e54730512b8cf2080288ad143222a44aabd9c337072d445618e9114af5719b412d579b83d260d219bc3372f354bd603792f4a2430054890579f802a004c082579d83fe007c31e82deaea70234ba94781a5d21e042ea579b828e5e663c182deaf1b228c142566f8c0203bcb375781875e5e32b80c5ed075e0374b80533f80fa4cfabb9c3c32ee55656307942e856f0f3415b4545ab2a58a4a0393fb2b1e1512730c7931cc15bd637b96f485df0e64177577d80a60a6abbdc387033d5dd695f8805302a6042baac39d10255d4e84e909f08824262175c8b105d54eb635393acae97060c1a4572987424b8ab8dc5e3122d5bd63ca880ead631c44b9b566f8e5e4e62a8cc6390cf260ea886c87f11620bba7a6c0152a313c0e06e819e9c170f3410783c50c0a5be4886834082af055c7818e0f0df23d320abc1570dea5e620abc1571c15595e16783b31d0a59bc193552583d25492b22c1eb053d58762f584f9094957c60f5825a8af31b3c2bc55e785361b7caedc6790e2956de05b8468804b009400f8106ab2f17ac2ea84890a853cce3cc8f32aa9f1bb414f477f8efe1ea2a92c0e10535534e3c2850b05bd0bae0a782eaa90f) (ReplayFast.packedGroup 6 0x2ac40308aab0f72108c564843f0ee2409a826c2011ecd3fee2b787da9fdf1dc43684fc7901620241fc912891b7236ca304fb7806200cc7be4faf8cfe20247444f998d3a09827c4c7e70aee408429798149f0f2b2480c4e2f900e5b342bb4e2d9c5e1c8c7164e8d80be3a2e49e88631c3d101623a84049d1314bc3d34e879fde3facb5e8ff49ceb017c9a44e739016201cb674e1f88a252f2105c05f07f2202c404880703ae64cc32a86570cfa387c739820b0fca15ac73a420b9faa419c3fa820a9ceb20242e688070ba21f742c04e739c3e2024403905d2056416c3f28037012a15ac42e904d2646515a70fc809100e387c82e902b0fca113c2b5904c9c3f2024403845908a240cc814856b0fc92a8e222845120492a5e32c874f0d8524ce1c9838f067e080411685cd0ba209841038a970d061b3434c869d0b0e24cc7bd90231ff63f54820931315924152499d079072a0e3c1618393067e3ffc8018e87154624cc7398fbe9267201c18e89331cf639d470f87251fa13a1e1ca838f0586201c7448fbf1fee0c7c2aa8e1f1d1a1c947434e89813222644748e891f81387e70f8e1b0f723882744c31d100e1554c8e8e891d1a3a1ca0787f10e463edca52905095472b242d24a9783ae0e4c1c7833f04020984339820710162024c9986550b9a17441fc858707260e3c19f8a971d162a8c7bd9041087240ca551c80715460c741928fc29d173d947f684391fd52a8e5588aa30f722aaa564c8070c5a20da54bc5cd0ba20fe42c38393071e0cfc4038a9715922b64460c7c720463fec18d8fd48b4b16947b89037087240a22d2c5a51ed6110c81245a5886a113c7b642079012201cc2d4201845a091c128820728a608042d29599118125867c390290892410a460d93f29ba2304ab294dd118214c4c988393071e0cfc40387df0a8e3f9c7ff8fa7281e3f02460d003086e400243dc5330f4d16961009453040e0944123822d0b9a174446099310b0e3e2443d8faf12c2400c21b8fc51fd6404c4eb831b0aaa1fbc3158897281e169448a8fab0f9614cc3bb903092c3410421b903290f717342e885872aca50a4288853110f6408c7fd8fd51f765064833487b87120e4c1889931071e0cfc4b08fe91f8640547d49021027a1f9c43d4961b26225847df8fed1f4a3fe418f855505ce39324b0c7ef063a3a2c7e98fa11f8e196c173877712c25142745c7ef13ae225c48a8e8b0aaa40fca0c8fac9d170c74a078e8b1c9a1f2c3c88fb89f1317342e8858707260e3c19f993d206e40547f68fc72082560418d854d1d11230610085cd0ba22304b504f87889a114c81348c18402514c1038251048e08b4b51807507f2012440583950ba60e3c40383930ba2075ca4280a1021e04ac16080bb005a04ec0a688c11f124d1c7c34f8987de11247e48fef202e3e247ce806913ae074401e80ab29e13e1e7f58f87204e3e64817993b815603da460c67f11815a8e03a96a2840308049b19007040e0124a298453320a4012c97c807107156063f687f9204550ee27587e28403514c1038251048e01241168201287664ec81b8453206950ee024990484030124ca0943b2aca4e842b78531040150eec828faf9f5e10f422490249f5f40d421b9026840364c4024839507120e4c33f9565082a50a428883110402036c15086ed2d26400c21e904b2b0264bca1d8fef1f5e412418e87ef0eee53241738960b283511cc9fd003327b1104803593b888210f4c829042ab03196432d992b20925a4c830545384aa40224a5c06f28a5081e12a900912960944123822d040d51fe80a806d1fd150ee7f7806d20694d1e351874a8aef1fbc3f69018840f1d241c783931fce3ffc34585770682404418e809928a2081c03290031f2e201cac28e7b201a1cbc73745778e923ffc4eb8fc1274e15dc21890028aef3ffc4eb8fc1100e561ca2893c9054e0c642a3943b201a4d1c2bb8f96929709441238255045a075c46c893520123f9c7ff868b02da403c33e947f2022252c803942920024c9c32e8511080e14cc0208fa692971a2c0b6900f101656043fc90010c6250f44a5900b0d425a4cc9cd00d326f1d4c802547f8d1605b480787ef0c621b1ca1e865d20164004c9994292d26401c802947f326b1d4c80186a3201964ce405880903ae0fdc33f8654b2631a243458fecb25f4074b499016b25b40e481584391ee564ae32e865b206164a600e8468b24f19ec967592589ae1bd499659238cba10dc9ff59218d321a9412e42f785ee50fac8fc68b0d8d6476035855508491b5634c87650da94f0634593c0904318141e193950e5e22144104ea587223a92b79c3b90bba5bcac8dc7252705646627180eb3225645e1db85f9271d3c760798f1cb22b0e8c37b932c9def201c77b59138bf21774c0051ad879a46b2c88c0ed099a600ac87c3531d0964361b68342b21700dc3318406b213091c0515421806e090434494212999641e03894a68aeb15d4ada590580e25a6ac81c0d90945640618c874928a163fe08784f6a7931a5c9e458fd854e561ac7dc68f108559061dc85fd2c82609ac0bc5f7302e580ac7cc5f90c364e04b7d58f7aea232bac7ac5cf0b8a14eac79d8f1174a13445d658f189be136475f58ef8262128ab71c5f72dc563b62f5853ab1d713742718b9cace317a40cf52cf8bca168c96754b5ace2))))) (q (q (q (ReplayFast.packedGroup 6 0xe5416088070e8e06dc1c985d120123e5c7f3900d0d360d242c38d029c3710f48024e19800e552254bc00700af015ca90495992b22a5c81b843320852a5e2238435206925668129027087640a204bc0970d6f3d9c35ac007297d025ea628e1908ae116435a80970d6e08e44ac93451fd525660eb867f12731f947f34097800e025ca90993312721fbc3f38f890a72015c82449398b9a0fe40eb85c71016174c33f93ad000e548402b904a812f202440390290e06025c81947038fde1f9c809853920611ade1fc80071016174c2e685c703ae4004a90867f1bbe64cc487956504f21f949d682e10d061a8c23585110d6e1c0c82890650a5e418c3bb87a112b21d24a1393631fa11c0ec9986830cfe1c0c3618a970e9a5262381c90f08d6001ca908279126e24d44a0874912721b743a78702927340142e683f903ae171c40585d30cfe4eb4b5e9227209e509c9b18fce8d6f3a1c7fb86dd0e9e24e454b46b59c320fe440585d30b9a171c40381d70cae1adc32c86b50fca4eb47438e1b204e3d7681498d92059386e003838f0726377cab29079060a14bc1a0901920aa0c746cc4e1987f2202c1ca85d3101217341c785c7100e0e4c0eb83ef298a197422894f10fca4eb432a86830d46558402c807f00f601d42138f6106920b2c7ae8f651ef63ddc19282ad03a2386c70c8e21041a1ca43df94b2aac353142288f672a6f001ca9b54f1a98a1134228867d0cf218e432e83ef085a54e402c807f010201d47b08f651ee23dd47bc8f5d0d164c4c7bb86dd055a53c48268f7aa9e307443bb83250c6e226c10654c59d164022a5fc0752a6d3a2e0eb86731f8d0436a49967d2655001e00393450219387e02e8e1e8c633ffc8078fc10fea01747458630a8d73ffc80787f5229e18c4803946b126d4e6e40588070e9a1d3c3a0900c9f5f325464386ff182d043608690029f0f00dc9cd47e5901620241fc98b684031da43a0410d840204347b3416d8ade0cf2002c6ef000a25ea086c00704924024003822d1016202434484450fca0fdc33f993327861aa47c3810d02da52f43fc87ef20aa3ebc83354bda87a18c43a6940f2933202c80596c52009503e3a9900c821b001c3f299330d52085c109880b101219fc1fb93c3088a1a2449a93a72d3e151c808900d126252647e0810d1f2d3e1e00382451ffd1f967c39001201e018411688090cfa387c42e93230f4e1444a1d433d9012201c354833d0fc93e1e800822d000e091422280610b1a3a2c7c353cf9012201c9e74f878d1253340b6874d1f0d4f3e35487da800f001c7f3512980a6559a826c809100e025a734c809100e5f62003c201000e3d9a499cf6f08a63dc204bc6a70ad61f6a003d40f000e1d2449a8e69045a24cc894844500be1a2c80085393246403c3f38097209a4042894d40f1cd211140038749126a017c3458933045a64cc29c8097201d39a60038749126a224c991940f0d1624cc116880922524f3ca5f8e69292f64cca5e9496a79f4f3ca5fc5392002401ca2b900ea8a740c43f99028a87719742289460a79f202473496bd0cfe0e541c485c70ba255944b4853f05424f3a894c0070e9224d4a07868b126608b429c9453326652f4a4b912906ce50eaa5ec65b201d525e8028457326a1b12a29c9330a72001c3a489351132218c4499323281e08b4c959453292e115c2289026a92f400434586c500be00dcb60809309b64012a29c9330a72001c4499323281e64ac800845128c21444a18c62b0b59001ea078933000e115c228943106ce4004802943b921e50ecc975431a0024014894d3fb00af015c1ca8389225141e632c865b20c25af48244007845a24cca078007108b1a2c02f94c90632074440488072002197429c900f108a1b1cb6587f32022401c3ee96d1012e400a422c65d006e0fbc49b893d2646218cb60946101e2024c2888fa700a60c0c0b3813b108a02fc0ca8f828a7320247344007a81e24cc116880b0ba620242e685c703ae0fdc33f800712aa4eb480896cb0a71255600399330d16017c4049003012e14e6734900e812f201c32d96cb12aa1b1480890070e9a1a848068837286e18a48024007b2661a2c02f94c9063224d449e93a710c6001c80686a30d42400c80894cf284e3f0483c8f97095a531480295831f05001e25482a72ac23e5c04b90050ea6001a04bc93d10c6560c04b8f82800f24f44318937128219fc1fb805f0d16074440585d30b9a171c0eb943127f609e4a298093000e00c40198f831f4e5b5480586590dba50dc381897b200611ac9d6853920221ddc8075453821e045c7c196d5015e402c32c9437200601ec0835431860652fc7d3541990b64e9c9e485470fbd39a61828e68a81f24cc1299008a79f0c0c9fd534787da1f8a989c80b072a0e3c40386a32b0a0b043a55129ab065a541505079a74e4f242a39430926708044998260a09b202440387db0fba151c18c8ab0955710aca514933926617341c783930ba2075c3398fc715561b3434d834120f2201c41b88390386062a555c1d70ce63f1c8268fff126608044058809326619545559002835718140d55079959215f2555caab0872276a558d49727912aae1168809100e3fac34b8aab20661f6c3ee85470ade0c642d2945128865a7a555cfeb0d2e08b41c783930f664f3c18e8341113223a419d9029100e) (ReplayFast.packedGroup 6 0xe00285891d3a001c00184b120563dcc07895732ece4d747d940f181e23a74258902b000a162404b85c70ba214ec210905a81e33a74258902b000a162404b85c70ba21cb429d905b1daa1fdc28a87e91cae406c82e830301e23eca258c003000a162420d88090b9a201c2e884b10fe61fb43968f7920ce08e49ea8ff88963400474e80050b12000c00388091b7e12c433e9573060a5d9c3d744b1800a16242e885c70a76025c80784218a2a3b4a001c005000619f42c48f6e800700142c48e9d0b8e174429d80032056416c21081771f99108628a8589083617342e881690a9615fc65b40038006403a017c007297e0c0c2108679152e563a001c0050b1217442e3853b083617343f98003096205a42a5857f005e001404b86890fe616947f585150b41177e7f385a5846e3ffa258cfc102ef01240038137289d00be7a48f290f3a145428c8e6506063eaa001c0050b1217442e3853b0006169480840038d12001404b80072686000c9bd8fc08007001c354983d0632174420d85cd000a16249a1857f0f661fcc25e8097100e238c473932328164d6c0bb806b20021454a198003005d05de00393431f8100be2a58f2d0b3a3cac0bb85dd31f100168039499005e001425e80971002201c31485df1dbe3ba4773865b0d120fc42ee85f70c2a247448f92bf2596207440c836f06f60f0c409874f0dba504449a89450e6212c44618779159e210a2efc02f2932177c3fa8ffe805f5264403802f0cba19647ae402f8cce24dc49a93230f3e403c0028097000e075c33e8703005e40cc0fed3a70e92202c4048807149236dc32a86a90d423fac81793cb0e5e561a017c0072ae619f404b88090f4e1444203943b005e010401e81fd1ebe3df4b5b8d028ccf199c3cfd0530e5b19f47b746678d12025c80786670e07001cab9867d0d12177c002809710121c0c81190131f5201043d38511080e23649d3872d11fe4f3c7e1854700d6108a396c6890836025c003838f100e0e4ca3f8fe9084608e42a38f690fbe53c419f4703848208dc7f3867d012e202c40481d70e063dec35489db0ca91c0e00394b28ccf1b143a690488bbf401c314934681e340ac33386931fe601b434b81d107e2171c40385d1029e146c078854311b21d249d385df27924f2c350854720b21f7c18c820d0e5e1cb479c96131e751a4e40488070d520cbc3ee45df9012201c3ed87dd0a8e0cbc9e48ff28aa736d46d5879d1b0d108602483031b86059a002c42120f21d343498e9d012e001c2e385d1200e14e4002902b0e0664ac3608935274e24c47e294f11ed65a7c3cf8543297e18e4aba8feb047236ca002c5390d26025c003855329e2177c32e80050a2244a47ab8f79262a24d49d38a4ca62b1d3404b854f0d8129363498a4c9eaf144432e874d0d261f9c28d86c1126a4e9c7af8a4dad3e1e7e2a3955e800b177c3a68553000e53c429c869307e2025c2e385d1000a52fc2a18c8a800b197404b80070c7219e4aba80051ef241847fc9461262a5ab2002c65d0eee1f9c36089372646256ca1d840708061e7c0028f748bbf3a742a9800729e214e434983f1012e171c2e8905b1ee6199c3bb85df11b229346458543297e18e433c957520ae3fcc0e888430dba1da482c4a4d8a22146c8948fb28bbf199c04b80f128c23ecc28891288aa717343d985d10836161ca23454f8fce403a210d0072932400483c8e9d084219743a68693012e3ffc3f793490d8224d49d389312a6e36fa210c65d0e9a1a4c25e83f1012e001c4008807299a24dc49a9323274e24c4a108f571f8653c47b480372d3e1084a1d96c10aa6153c2ef845d1186247430b8db70f7e1dbc3b48629203a407c52686dd12f55086349874d012e533449a93a7126219749a4953728423d9aa9bc00729e254daa10c74d00c25082ab0c80707da18bc41e555d8fce412429c9052aa6f52cc7df53a5868208d49d2534980da4d22a78c049085d52fe029955ca9670124a9754999d3a402283cd0072093201cb6645a58ba2171c29d85cd08361ecc2be9001200e169480750279f4e55cc8074f6f800e2024ab997670f4d3b96819922708ea3e4a74ec0072a7d386670c87270e5e3b9270cced10e4a3b2a681c0a7152f0e541c48e188b4b14543f485491e51025e04b8d03152e3a7448785a520923e247b7843f0872409a7b7cf6f08663daa824cd031d3a243c04b8a970b4a3db4812844b1f1240d274eca971a06025c74e95650b4a3e247e7c0070ba6171c8244e9d800e174c2e38e9d1f9e412625096b7093d3f3e68180971d3a169454b8f89900e18ac3b888369d3b3a7454b800700a619cc0fe8d03012e0e541c494a5208a5af424882a09d3b2a5c00383890b8e201c1c985d10db23e2474e8fcf2a4e412429f83110c5a61f2824cd03012e14bc822d003207340e47b7843b1ee140e621f844320853f3e54b80070db23e24b5b85d30b8e1dc424f4f89800e174c2e38f892a4212843b684a69f130e541c496dc952f3e246818097325a3dcc81c843f152e4112551caa31eda10dc7b54f89812e340c7438f891eda10dc54b8f6a9f13025c6818e8708a2111454b90249d0f4ee47b784452069386609982a09a07025c8018e191a06386e80284332001340e70c9537012e001ca909933121e029c1ca806f00e601c41c495bf2006386c7e085cd071e)) (q (ReplayFast.packedGroup 6 0x10646df830502ed106600380032a4212f448794c1012e11c4a078db083fb10142738061000664cc01786a910160fdc404867f27861a7c0868683012e001c2018dbf08e207f482f9065203e5adc3f78f8f297a00c443241fd88e2503c27384bd0006025c00384ab03fa4ef46de95730a5e3edc20c877288e30434003905720b25adcaa88f8c83fb01840869551286e196c0fe44059016000c1fb88090cfe00bc9e199330d3e04340039521012e3dd47b98f77281e12ac7658711121d100e3169346805f3d9c2738061005e1d3408680033266001c6ef8097100e402c7f396b709623e0c235803108064024a0781250126216c3a498fd0e8d100e7f3874d100e1a6480684ab09ca02463098836805f04340019933000e00bc7b3900b20125adc34c8f8301224032017c4031ece1abc20d800332661ab408680071bbe025c4038061024a101423884e7012600c401744e7821a001c08b802e88e3216cc809418880b04340038ff51fee5adcaa88f8088073d9c7f380070006377c357812500c264cc350841b021a025c105900b20225adc9e28f831ffe045cb3d895484171abc001867f012e001c019820b2d6e489c7da93c5297e4072105c0030cfe025c00380311f6e52fc105435f895a12ac7cf433b9d8e3b4473797f91a590cbe26c8f04846f15fc3ef420b9f1a3e047c998ad1f09080680684ab200505dea5f853e824b02141ca838f314a36fa086c6ed097a000c00395210ba6171c48780e30949000e11b8e8b2012075c11b81770fca19f432b800729260494745810d010a000c25e8fcf012e1d54800846f1f0e4c8c49b900f1b4e36fc19790110d0e1f9c3604177a002000c0928097021a08dc74590090eaa3e1c99189370675049680581250006001cb5b85532001049600184bd1f9e025c0038da7046e3a2c08681d72012402c11c86791271043635b8236808312bc7cd4003800608da002d015071e0e4c34d869f20824e947f640039d164024802800302ee0014812902f0ed239ca002c177200a001400190031016201c35a81251eed001611b8177200a001432c8097000e010429c810d20c608043a69560840300dc1f78659100e08047fb81d10d1608e402f96ad290224dc49a905126461d24826990b2d8253246da8db720ca1e4c37795008403524c18c832f20ca1a1c3f387770d8224d44b187cb0a8e4caa086c80b100e1a8c3a58741054e1d349a298a3012e3f9c02f93c0808305dc80280050cb2080402086af012e001c1c78393203e09041af914f021a0cfc7e88ff71b2a0c7c105435f8d561a9c7fb8e7520c908061fc8177200a001404b880b1012075c10086830caa19f435780851b7e00dc9cd946b0c61080635780851b7e001432c809704024c8c49b86c5287a4e6c353922084030fe4405880903ae403480386a328ae195433e900e82ef401400286590d5e025c00386dd0e9e1a14100823706be40047b38fff1b7e0fbc01b84030d8a4c8c49e88631c3e3f0420290072902235cb478177201d1016403856d1b6e29142188dad12f61efc8084177800e075c33e957302ed100e342874f0cb2025c49b86c52d5a09049a28fe886bf08dc10080050e9e0d7c49a8749012e3d9c9a28fe7047221121afc005012e3d9c9a2833bad5a3f9a11bc0032005080600186b5200505de3f28fa4800b000c8018e8b2012202c4038005024b1a8c1004041a68a4c4a002c1d7000a010443e87e48083001c7f382391ece04dcbdd4005a002001432e83f9012e202c2e985cd0b8e075c806900b0d0a19e436394cd275a1d348088e2f2d325572002c097000e24dc991900b2d6e3e0c01e96c108d61dbc258400382ee202c403835f06760d7c800804108de11c4001876120020104237900a8007000c7e784b120ae00140334041a012000c7e780410962025c80587551d7d019e4058395071e201c3a087470d4a0b02020d00906be019c3a6900100063f3c04b80070d1219740028f97095a0c0c77a88e311d24c8c49e96c108061b040208793204d0016003852d1f063f9c002800704723d9c037812480cf0d7c800800509ce019a078c6a50e95019e3a68067012e001c404900b20123e5c33180f1080a14b446c8fe7274e08e411b93c91ece3ffc2a380a9298e4eea273c76106bd1016344865d2d55019e03384ad0226139a1afd00d00063f3c80084ab06be10140018fcf201612c640595da86bf0d7c80080072d6e12c42a9c4711f0512c625580031f9e025c75c435f80063f3c800835f0ee510861e185dd2dc90d7e33984ab10160d7c38a900b080b11bc3a88ef086bf025c75c846f0ed6402a092c1252a350cee34c87650e810c0e03384ad299d0016002900083fb001c83096b71f210016002817780064012078c03d08090016002846f08e2001c017cf832d6e402a002c00700063f3c5ff4003800a162439694990d12000c0028589012e001c40485c7100e17440eb853b325600bca2990310d8e24d449d93a7117e4dec7e280f10a323eac0bb8f6b0aa60cecb4f82e1060640cc2a3901303fa0d7c31c911081e316242e885c70a7603c2017c0050b1217442e3853b2932000c04b80070b1a10846d585150a2e3de40178fb88843526400180050b1a1a2404b84210a2a40847bc87f902ee22f47e98935274e4dea210c0050b1217442e3853b000603c604b80071b55) (q (ReplayFast.packedGroup 6 0xfec1fb8a8c9cdf0edc1904b138c9a18fc38b481990322c4c53786f915d114e6a618539117a16b429c88070bda4ba430685aa950328fc54089b09b87184c4204d97b1ca18725b1c00305392c0e1e295e095e719f4577caa332592bb630e861b0b2e17e451d4acf9cca06ec55088d70c3628ae2fb85f91481235e48e891f257e4b2c51588af11ae2c6a550c003072a0e2414e4a8196065cf45404a8d8bde2d8a53fc39d2c6128c61ce938c928b251426584e31351285e2ee839d322d27ae1d78dc293cf63cc26b98ea93570fe41fb89ab2ca210dc4d7c445216d26ae1fc83f724aa1aac93a46178c2e23c449145779cde201c4f38bff0bde387c6cb860d0aee177458b8a3f15ee2c0c4d883b70b22597a2bbce6f13ce2ffc2f78d97100e387c306893913d615dc51d9911135d15de7378577322226ac5b7859119c515de73780290046041451f857714624e44c6f83b507660d7450e8a25142e1cecb2649e793ce277a4f5ce6f15ee2bcc5168aef076e29fcc6d49e79cca27ac4f34a7f873a247c49492cb10ae5b7cc0c8917321e0f7c5768789151a2a841a597ac940f0f5456749eb9cde201c4f58d9725d220a45038d97097e17d4737861b123a24a4962885714fe28fc1db9803272a039c5409601064229ba53fc5f5097e186c48f92cb07ee0ff41ce96df3032245c3c49917145e28840b18542940f12fc2fa8b171476600c30d80e701e6247c53f92cb2c22580453549eb8bda12fc2fa8e6f0c36247c9658a07141e5b7c4f5447f88fe0f7a73ac4bf0c3539ce1e089c49cdf20c44ea4e658bba176c5744e2f8bea17e45164e1f8bde4ba26f7c1a92ea2372e0758a7a9b87035c97d4d97900e5d82696c5ad003529365269235216124e61fd83f70e2224e246ac3590f2a0e7448b930d13160ddc46a4d0384ce03ccb154bff87f60fdc2f784ef16c703642504ae38f52150a56ec0d92e992b3e39d82c6952f4af4b3c4a69acf24af440a4a5f8bde03640cf4a4987722922188c3a506212936855844508a248a2524c39926224d3a522c39d2be927c61d092f101a526b6b7095ce86230b4c1b0831092df12fc48d496387725b924aac99f13524e544d14945935a133457849398bde038c2534931923e4b2c06948ff89b2186a474d3810c29239e12a81fe8a7317a429c48d795d6584453948bf839220e245ec01b13b521f6303857c908b4c0cb6f481990322b8c37f8a6890331bd437b8a5e89cf139c8fe46ad8c0e15fa350d201233a0a0c8784535826e13e2239c3c9276d006e356801b08761a8443e83f723d9006e43e86a10d5a191c31f88190da21a8429a86ad1032008c00d80a107ee0fe43b5925b0eca497492a812b026244c488184a3095e11ca350c6ad086a111c43e86a090330fe41fb881924b2114c92a4819888210ec93146ad87ee1ab440c88450c8e18fc7f7484587ee2114356487d8a6a04dc00d8023014214d2432c3d121fd211690a843723dd2066904843323dd1de64b789888e0706ec0c3453587ee0fe4381872d0c8e18fc36883f707f21c0c29a87710e5b625c2218459089e4962381c5350e5a1dc438187788f3f18342ea470387f20fdc38186bd886a110485d45358a6a1af23bcc3f907ee6262396c3f707f2191c31f872d31361b4486a472d8c7e191c1fc872d086a113436890c48e5b0fdc84b4703a16a1b0622690c48d7b0fe41fb86bd2172430c21990ca8d7b0fe41fb86bd087e112c92b46bd87f20fdc930843924e51aee2fc83bd28e91ade56e879315cd188e31185d48d430fe48fd45358a6a0fe41fb86a08d6b0c643ee46ad87f247f2355c4511b2d11ce2398ada8d431a1c85a843b216d1a1e2238435218114d622785348cfb008c00d80a08ccf074c0ea884a8cb70f04c8c465981da2232318c5f515e51696503859113e116864ef84bf13cd15de4cf84cd1459154e2668ac28a73201c30492e88a6b0fe41fb845508864952054c4ab0151139e90d855522d5139609b920889631b7c37182c688e30444047409380b6045422b80928833197c362440787461bdc2ee881282ef012c96c41258ee60a7c6f7410da41608f48ee40a9886655f4c0e4057891e19d420885350a4e1dbca5a862109e500be0178dcd1e961af476f402f805e372c35c8dae805f1aec35f8edc800f010c2034003805e401400380570005025e0088b62805f000c0038ddf07120e4c0178125012e50a429884030621025e0868003326602a404b86a90bbe02a408681771ffe1fe48034177800e302204bc0a9021a001c04b81771b6610162bb958120a905de2028003021a02a4c9985cd0ba2401cac085df0d5615f466340a9824a00bc001867f000e171c2e880a902ed10162a381fd29fa00ba105d03d20ca152482841fda00640442a49006824b5594001410d8006243c01780072a420e541c480a72b7e1b64804402f805e1014017900303ae000c33f87e51fce000cc9986a3281e001c6ef8f6703ae19fc3f286af024a139c2e683f70b8e202c2e993ad03fa0c14017810d097a1a0c04b805f0416024c431893d292d07f67b3802f000664cc0fe86ab200507f601781fd080b531480141fd805e400c00199330cfe0fdc04b880b0ba617342e381d7275a1a8ca078fff1fce017c9e29010805f000cc9980071bbe19fc1fb880b1012171c2e8802f0d3e4f0c20281fd2aca) (ReplayFast.packedGroup 6 0x3ad463e4939803619e4b4e48ff802e504a474c01b290e2c2245ec37107bd2066ad892c1272916962c896e48aef0d741f14539877217dc1fcc5dd1461008e07e83d32665006e01188bd13f215dc00d883a804722f40114029873a338a011c841003707140dd83f90b4a006c0e489f90a72008c014899f128a26a408293df134628941e0991313611c66b7082de86570b3c19545a5903206ec0e489f90bba175c1fc801b0a72008c0148945020a4f7c38c880725d218342d2861d123a4b1454047198a72006c0148023037604149ef8718903306ec1fc801b039227e429c8023005225140828e2f27be20644748a37143a28b4393912491d3186c48e92c51ce637ba40cca251b9628b238cc3f90e3101061e380408e3327fc50a89b72e2a2712365c36126e919f627186518786646a31fc3c926150ff606b829a87f30ff40e281c913f215dc00d8939037628ac1fc891d258a4afc00d8539004600a408293df12aa18fc57c8a83272a290231fc63f145a5dcc53d463f8cb256c450e43f987f2186a1fec01b039227e449c8e6487f717dc47f43f791d2566a020c36110e9006e0e489f900822c0400d84bd1a5a06ec1fb891f2596297456a8ad330962b121fbc61b15da17e4517435f8f266312020c1c50082072427a801a80830d7c02085ed25d217c400d84bd039219f44fc435f8376071400d84bd039227e42bb83f70b12187448f92cb06be26841fd89b086bf0d7c4df43f78bda18fc32883f707fa14ec29e81630f510d7e30e891f25960fec58d8a3f06be2bda1fdc5ed07f60fdc1fe85dd0746631440987890dda5d042a146b78bba631233ec9bf13fe6454507466387da468c84f823b23c119361f682628c8f1b2c4ea822f2c4d18c607596808b43245c2c895c08aa717bc250435f878a597a094c5dd3129006e4ed801b0c8e18fc09486d106be26aa094c1290036154c01194848aa70fdc58984a286bf07244fc84c509ba2bc200dc1290082387c2f883fb07ee61dc3768a8d06be006c2c481c913f2168426f867d0aa516864d08a4b1361154e3b589aa86bf07244fc857702520fec1fb8a5d15b22b542fb85dd074607144d298770dda204c4c488f30bba154c30d4129839227e42d0835f241a04a4326863f2d1904a6326863f0c6204a438c4631a41a0d7e1af812910310d7e0e489f90c8e18fc40c85771cca1b5c1af801b0b1218c435b8a6f14e617dc30a891d123e4afc965959d122e296c52b83c706ca0b4cac686628d6f07244fc881906be006c2c486310c7e191c36b8e650aee269c5758ae90bee185448e891f257e4b2cace98c5122e2a6c3c486b715120d94bd649a78dfe283a318cb1715ce29ac318891a8e3b0a0c90646638376286a1fcc9a71352136456d41298a72193431f871d0ee501060e489f9025201042d09004808307244fc81290a72010400d8395071e171c40383fb07ee127c25086ed14ba2b5456c8ac307461774409897f257e56c453b82c7024e14e40e489f90252010400d838f0b8e0fdc1fd849f100e2b645618ad50bba1bb452e83a3102625fc95f95b114ee0e5452982c68253010400d8807039227e425e83f914ba2b540948ad887f3198c011802907f2010400d8ad514ba193431f871d157a1bfc8054663872a0e3c29c82c70082006c403876f0cc6402a46bc3c30e5e03bcad6466394ba2b5456c8ac314ee1bfc96b8abd17fe2692100c0031fbe3f6c28a8fe2825b072441b41298bee6454566404180823e2409682010082193431f8023005204a438b83f989de3b42094c12d040201042e383f907f60fdc253812920162bcc23583f720020fe480490030cc6000c29c80230d123f5c80680430e9e550c116823f2d663d9a096c04104024124326863f0e3a402c3b8812d07da19f40018dbf04c6235a096c3f907ee04b4577835f957a297437f8ad484030804326863f0e3a0d7c8058a43145212d47cb4a298a724032100c20106bf0fe480142019f2e0fec1fc80410b8e008c1fb8201094e04d41af8ac31f125214577435f87f60fdc2e38201094e0fdc29c84b5205e008c1af8439290a3dda1afc9a501da06ec514420187f214e40208395071e193431f83f70e2e13bc3b682c70cfa2bbc56189a501de29da020c5890b8e201c0e489f90a720fe41fd83f70402127c3768041208e40d41af8f9d096a2be457b8a630bee17741d196bf0c290d7e100835f14a7008c0148ed080830804011802914a60104768835f87ee0fec2e381270941010629c835f0081294e2e383f707f6080424f86ed0b12201c0e489f915f22bdc53185f7149717741d1884f909e204a4d3c4bf099a269a100c64d0c7e1c7429c83f92016290c100900494872bdc56d86ff14c528ee1ca8b62808314e41fc903d008240d2512ca25134603b450e4a2581e603bc4cf4a21b186467a4efd3032c2127568db823323c1235e5258a530dfe290a29cc53913f222f631688bc8a7327547698ebf0bee3a2c29c85770e421d8473293830c360f141df891d123e4afc96589df03762b3c46b8a3f1476289448b92e11441277e2fb81bb1db9235e73288d693ab27547698ebf1d161c8469989de9dbb22bcc67881e91af235c30d4ed39d16168243dc87b06193b460dd81049d7f14e42bb8a149a67176c6994e9d877e4e0a745c53907f60fdc745876130ed3a2e3b48538951b)))) (q (q (ReplayFast.packedGroup 6 0x20242e388072d121294a858959067607f4366865515ae29d440c8a2683fb0e541c782c1100e019c50d900c83a353ec40585d30b8e201c0e881370136082c4ac86712a165a2425241d18042007c023880b0ba620242e388070ba2029c0e881670036374429d86712a1619543668717106e18bc25241d180c2000c404838907260c3cc4697cc826317341c783930ba201140989423014e0284116805900ea01c4037833f03a215fc1038195071e17340db8393067e000c0fe83811f863ef41718fa08703000c7ff82690b523ec41718fde84d3000c7f282e31f7507f6001839307120c341c7833f03fa408c80c8fe91f8615341928e4c83fb07f46228bd902e231420fecfbf1f963f543f8889083a31734a23862d040e599a04ac0a1008e067a030c09500c103d69a29002812b0fb431787e28127000c7eb40618006153c030865f1fad01863498061012a07f4201854f314610647f3805f0632000c04980f5126e24d449e936b274e218c1f681d12ad23f920e8c003100e39a43ef854727923f7401a936481eb1a2cc9c86c48127153c030809508061a4cc5184191fce03d40018807012624dcc8f87bb04d1024e25483810a9e01847f3868b03a24dac049897a8953018404a84030a9e1a4cc5180f500060974523438180c2100c2a786933146106440387b70f823ba2049c061012a07f4201854f0d26628c20c8fe701ea000c403809304d309746db40938d16000c40087bb0d8e24d449e874910c612a43958269208e3f847ac803503ca2494049839f0701106604a806103fa4034349854f0806000c20c80611fcd106602f8fd70d0a53243a48935326e1062349cf6701eb153c201809500c207f407a80031fce40147eb900d1f2e503c32f8233055a01949e040f5825601bc0018fe7200a3f5c345940f04661064050893700960114991900101ea3e0a2a7c0952011100e04a9009012a100c2a7900508a6401a2a7d005144a11248269001202211bc2a7440380c20254201446f901219ec744440383fa000c7f390051fae28943458233281e115c22984490cbe1b0c7b39007200224dc49a904d28524dac3a49011201e5b24a138fa71f8215b4a5d41fda01240140fe84530d6907f680480031fae3f9c119880908de1a4c80186c91562151ca63840303f91b26804846f1012201c18c930120221fb435ac403200d1a4e0018fd71fce08cc345880b072a20241c788072b0a1a8c1608f970e8601943a684030832401c49a87ed0e92404435a94c888df40240018fd70cbe3f9c119868b100e36cc77486c704ba24d43a493a708de5384801446f901201b421194510a8e1f1ca639010810324cc22b84592085018604a80612012100c00d880910164f0c32b86a50e96401480384530b9a17447cb846f010255d48018fc10afe1b22237c45300063f5c116824b1ece00d40498863127a5a64349901080c3025403099392011018604a8a29000640248028fd7201a11bc80184ab00c236a411f8f6729b2100c507406180063f5c32f822d049650dc0308f6688df000c7eb81cf201a4024342865f200a28a40ec87e5010208b412584191ece24dc9b5846f006a0794800867b0cee403c80587730dba3b8c565939e88df000c7eb8419126e4dac991865f0086550c237900b2876079433a8511201e3b544ed8ee68103020499585cd0ba24c84a31872494534d14512d0090f6b401421e90028e97202c40386a5057e1d2a392c4030b01127e001839507120a6ca388a3a812b006c04a869f049a516c36c87710b8e174c404880b03b21954338849f0eca4d14802900d2006386c8059001095611bc75c420192b217442e3853b0006174c2e694f5233e080444a8ec48417339c6db8d7b103236a204ac80b072a0e3c403820b0f6a1c9404a47b58d3a56143b282c10e85025634e85d30b8e1744201809528ce516ca0e853b093e401c802900b2002403c23784470a2a3aea04ac403100e5aec12b822d0006201c8038fe7200a3f5c8068f6720161a4402f8455006a1b7433287512a963e5c03d94050a8e02542189011144a1ed451487e90f76403c56b866f1f8d28a65688a1d1dc11ed60e894c9152a39ec73b88930f6a25ea512c2571ece017c116880906320d8ca648dd1112e403c48a949c812b000c7eb803500be17342e88581040e0c64b258094943b1b3c7e3420b8806082a054cfe7200a402c80680a9200127fe0018fe71fae08c47b3420b900e082c3b296b88e4b1dc4ab0420b93fe400c50a8257100e17341ca900d071e0b0c2e8857d041607f43928a1d1c861c8c7234a1d8e5e1c9c7a347259e2e38d43928f10943738647168e288417006c2e885cd0afa202c40488070ee21b3436790390caa2b1c56b8abf14ea1cbc1054a158db21d943b88a0f8ba217342be900703fa4014806843b09563b1a4ffc5cd0ba2081c4fc8331080615fa4fcc809100e1a6c3ed49db80864c8c9b580070f3a07924eacdf50f7637724e2c075290904ce099952a937f012cc8249b790120e3c403839306820cfc34d8ffa90f7000c4048389072619bc43d8dd09363011c9d043e5899a0f924d5c5030b4614ea4d4c19f0a7a14fc028867b091210524d3c849258e5dca4d2c01b05420a74057935093470f2c69049a187220e1c186499f80360324c3940d180360344a15495597f630241ac8bf6928b) (q (ReplayFast.packedGroup 6 0x201c9ea8fe4800f000c2a385490a963f9419e8fbc8003006c030800500ae0744003808103b2000c40588090712173440383930ba2197c062867b29fe195418686830d521b1c2be893726d600046c38e5d1cb2079410b803f1c961f1c7dd40018036001432f806100ae074404088091016076400380c50cf6195434186c712764d6c49a93a7126e4dac0018393071253fc18687af0a2217442e686a90afa1e24803880701ea07f4a268549000236b476d8ed9083e167449282130bba6314715897f257e56c20fed01505c63eb207ac2692045031600d80050cbe018402b81d1200e001c04081d90406000c40588090712173440383930ba20c3c06286770caa1a0c35486c70afa24d476b8db31dd2396c9d385fd042e07f49bd8e770a920efc19540c580060e4c1c48061061e001402b81d10102031480e906105ca396a062c061000a197c02b81d1200e001c04080f503fa04c434493ff00aa24dc49a893d26d64e9c43181e326f603140ca8f84818b006c0ec82e52d223e447e98f7900fa050c01680c5014103d6001839307120184187800500ae07440408e5a800f401c0408057000a018407a80932002001c7ff41d19012173440385d127aa1012003c7f9047a23740e880070b1a400a003c65f1eda3de49b693ff05c224dc99180070a221c7a0e8c23d0cbe20242e688070ba2074410089372d324f54820420191ba40fc021880926464dac003955527460794288846b04f20b843d786751f5e40ea0e8c073047a21343fc865f0d124ffc49b8935274e4dec0e88fa70402019c7e441d18cbe4ffc49b936b274609e4991955508d624d49d3893f060607447bf8f7d0403050c02394da83a3507c0ca8f9481eb4d1402b4081800a015c803844101e9019e023969a80af0014357806100060e541c483930bbe081c12f822f0102074410080670a9e3d8c7b88f79089a3dac33d94ff00ae25a41868f5f1eea3d6c15184a88a9f000c1ca85d3071217342e383930ba211642288fdf20a640a433d94ff00ae25a41868fb1209e0a8c7c584a985c60a0c6b74201a03211647b441d19eca11647f8406780060e4c1c48789061e1abc12f85df071e019c7b18f7105ca11040e88f6d08620cfc7b0831b1b09019e001839307121e2418785df08b211147ef9037006a0804aa98067110e10c43a489d71f951066a7f830d27e9100e2ef8bfc845f018400285df0d5e000ca24820780c2000c00286af04b6177c1038071014e029409b804b12c22ff2103c20700c208bc002438190ae08de1a68e84845f0e3c1c9833f00061abc12d85df0b9a201c2e887e3046e18bc2028581045e37546cc8dc90f8e4154229904a840f018400180050d5e096c053806100060014357825b0bbe0e241c981bf026e0e040389907014a0c34103804b026225846c3438180061abc12d85df0b9a0e3c40383930ba20cfc11b84050b0237246ea8ced2ff2366211bc5cd100e17447348236845f201c6db838f07260cfc6ca85cd0ba216044608dac840f20242e385d10f521c7c33d853c84034064172905283fb40fc172901480cf0e4c1c7834120323fc4033905483a33dec0018f631ed20e3c1c98f650682019e1179684800b4024030880b1012019c0fe8dd1000a3e24564820700063ffc7eb81d11ece401411d8200840f006cc3085788403361c225843f2002519c801400580c2201c00282010d9e04b441c42018ba220240fe8dd10b8e0014338853b0db21dc4803900f200a07448008f670a2a115472b40058036000c4058809000907f600d8003101620241c48393061e623443d800583fa3f1c32a869f000a096436c40058d361dc482286cd142a00147b641fd8c9262f20e8c0031ffe3f5c172900e8263000c0988fd91fc60b9c7d14131a7660b941748fa88153000c7eb8f830506402a033d009072a0e3c0e880a90d3e093cbe480a702560b1c3b280668153201c10080a90eca22fa054c2010c5e074403081fd040e0e4c1c7834113f205f40c184310d3601c41ca8389000604c414d880b0ba6171c40382c3054a02a43209689094a542c4ac8a2715ae29d440c8abe8153006c1ca85d30176202c404802d0caa012c337866d0151080600d81d100c207f41038393071e0d04218869b0262202c1ca85d31012171c40388370eca1dac3b882c3094a0a94a85895913b2195433780a9840202a4801420780e217342e8820707021f8caab857d031606340df801701410e061038071101620242e688070ba20e0400b8019282a06340e081c30afa029c50e88388703006c03880a50142072c0e08839030e1b34367986283fb01c409885d30b8e201c2e88f890c5a2b2443d883b0b5a1dac252950b0a8607f40a189b70e05074603081310ba617341c785c7072617440e88f89288e18b4564887b0b5a1dac252950b0a8607f419f82072a3e161a0fec073049e529a0e8c0610b9a0e3c1c985d103a2081c4fc833f268a15fa0e8c061071e0e4c1a181d10d3e093cc1e41d180c204c40e8806f0256028402385d10b8e17342e9931a83a317442e6858100c2000c0e8822d014e04dc01c8fff045e3f9a0e8c38f0b9a06dc2e88581072601841a181310ba6171c98d8395071e0b041c4800300c204c414d804703a20294050813729f60e0433886cf12b207f21c0c01b29f6174c1ca838f05820e24001829b1016) (ReplayFast.packedGroup 6 0x19c48f837511de4b2c4728477101a5d342898d4e8feb17744018d271a3634642fb8067099a0f9422e8375123e239447792cb2e9a11dc40685131a391fbeb318cf11a920d5426691dc81532d545ac8b4701522d5a3f2c00125c209b497783c90fda08a43f297790c8654cc1d2829b0cf21a1c3fa47e5aa661fe431f426983e619e41e489010c7e1b7c34c826886770f241d2826d05364bbc0f9800125be1fb420c92e1045203e4a8d833a8d532e3c25f8b8c867700041e483a525fa09b414d81f32fbe4bbc97087ed04520c0c96f841901f20be4a9986790d0e1f94bbc94930c861aa442687ef100262cc19d88350e2210543318541109e2e8477c8ec127d63ba46978ecd27d224741f2484f80222e8a19dc0e7111e160c19d922110f6213cba98bce90f75d4c5aa484f911a22144cb88af2ea64eba19dc33b24422e9c7748d2f02163b82426c8310fe9200640087ef8ede1fba400c0e710025e0420a8662900336dc6ca8ce730d236ca3f2c00107920e9497e826d053607ccbef92ef25c21fb411483032a6619e431f91c1054a1f923f6d5330fda1fe636f8761074a1a1ca99826d053619e43fad7810e291fbe317978109ed1fb69ef80790c7d1a1e1368001074a0f240ca97af072d198e39698cd0d0e0b2635e90b4847b198c3f6823d05911fb6841824123311f961e48bd3161e30323dac2c716220c0a3d7d6a7034d1d2e123983c8e8710742c992868e570edcbdf97e28e4b068455347038bb60edc364c6ff0ca91b1e96393948d8b19bc99346c38cb24ce41f246b590e20482349c5f30af11a263e987cd01e11a16c268017274119de2fc97e28cab0e74af683e08c5309b416092fb12720a6a2efc79506b2639a14bc0350462017cb5a94c885270a4c14b83968b9b1a6c3c180f08b8f0c7c18d91c4863b45c418e915e88e301ec9ab403180b600c4238459db2260dbc996458d873a61ba2bcc5d90c31153e3039368895b1f848ca87da81671b8405984688037006c96844a9803646b224fc01b30f111be00d98d4883f006c6d0441980365fd2202c01b2f8d100e00d97968727006cc14433d80365f120bcc01b02f10cae00d8b088607006cbd042a580363bda134c01b2f25097e00d9748845f006cb0442238036543a105c01b2f09081e00d95c48403006cb4e41fd8036581a0e8c01b2e2105b600d96688263006cb39412980364cda063c01b018d049600d93d081eb006c9e140f180361952016c01b005903161f898fa81034d54321846880d74d84009950880c301848a484ad2505018625584af226d001e02488e6800b14c448840018726201c1c780610002001c06280f1010201ac00285df0d5e000c12d95471d0e4ee407a8aa281e310c419f96d0818b001c7f38061000e00141c9838f068240447ff80030d5e096c2ef987a810301ac0038001000a1abc0308003072a0e3c12d82c1159202040628fe70d5e20247cb82ad201a1da4a63856b144903163d98061000a001c2ef80010b12000c1c488070726360c6c08d7f018a10641878d790f2a03c2062c061000a001c2ef8d81100e360c3d9806b0002162406287f501e303c43168d7c81e317742fb96e50c320dbcc4240c5a02611442248f692a92405a040c38f00061abc12d85df07260d047f380811ffd02a62ee9662810361ec808406b800e001435780610006096c0308005000e100a033c5dd0bee213a003c06b000a1abc030800300ce098c0408007018a201c6df81ad041501ae00286af00c2000c03382630102001cbe486a5000205b40628dbf268a0492003c0050d5e0184001806704c636fc06280810b9a0e3c4038393000e01e40db820a80cf01cc062808100c2001400093450ba617341c785c7072617440548007045a03c4a42806700063f5c8069003200a3f0432f806b286d03c604080f0815303c40b69345015208b4152812580063ffc7eb900d2022400c7cb865f0fde5d6c9ff40a980e6089c2179469008a55241ca838900060a6c35785d30b8e1284b4380a9024a503c9f140c5800a00042e985c7025201cc56480c50c521dbca4281370142012c25384f481e3202c40380f08253018400293450d5e000c6df82631d0e4ee457780f5893e0004314858900c2000c1c4880707262b24237876f061e07440988d911b2635bc6c680a90bee124448d8d88810301840028001268a16243578003072a0e241c78393159203d46df826302523a1c57786290ed211bc3f182c7061e039c040813103a314c42d64081900e06ec04041298036018400280010d5e000c07a82631b7e07642c4880b10120e2440383931b6636d46db862d1b5e17742fb96630c32365448f821d2596195448b8d8730ca16b207ac005000203d4062807315921624001839507120e3c403862d290a1f8c2d6829b025204ac0df82c70e421d840548ded1be637d467a85dd160504a600d83950712000c14d807303b2202c2e988090b8e201c2e89495014e0284109820f009619543ee84a10a8619d40548df113aa3b946f440f580e6174c2e685c70ba25214033c067263503169a287b4810336446c98ce50252363202bc04b08250006000800500c23ffc001823d1fad001ea8a83430445000602b934500ae401c00085d10ba6000c2e685c729ea001c030800503a2020406287b30afa3b5a062c0570002174400185cd1012))) (q (ReplayFast.packedGroup 6 0xbca49dc34b232524e616d8786926756ec9c098dc924b13342718dbc9237177460548fb84da5ac215ac3b50b5e16cc25c82b511f60dccb97447f88fe186246ec0db300d233e1ea839687fb0ebc1fe46538ca659e2450c34d059e0bba427c5f5271d213626697268ec71d8c16244c181e61c9c26091409037177432a46378f361e4431b480f83ba075c1d5830c8ffb59d417f47f5830656523f2cb190fca5bea14cc36305311f9649c8b148ca7232c96292bf032d0cc61a6831d873a5cfc40843078bba0c061ce8359152e245a0c7c5dd05fe061e98e98da80571bb4baa4027830e190432987a9071227440c7831d030e0c041838a5f06c6071c0dc878906960064010802b004e60d41988a3314ca2c345348ade86630cc41ef88cd2596282c17fc5dd3031065e4468197115d061e17f81870372266a3eec5970af11e9e965963886630edc1d98a2285ff0cc40c3831d069626f44d9899b073659e446692cb076e0d2c0e389f51406282c2ee980f303227a43fa83ad05fd1b7e2ee86188d0f1ef48b842ff83ba075c0b1831483330ab48de418f9336061e18e818f03320cc40c389bd05fe058c1a58a030d0e27a41d9980f14151a1e51183b72dee232c962884e85ff06f40878389039a0bfc272834b07c6232c95f89cd1266284215ec7fb2bba0f8a0c3c31d06960cc40c78687155a29b415e88cf10a2066458a8187021e076400c802103ba075c1d683150f121ffc35780a104b91a1e5018331073a061c0cc818f063a0d2c0ee81d70d0e2964b9883e31532232c46688cf257e4b2c42883ad062a1e24c0c880f0ffe177437689250d5e004427581bd0ee6288c390882f115e2aba343c331073a0c741a58199030e07740eb990f119a233c9658851137a0eb418a87893032203c3fd85dd0d0e1eec4fa882f1421061e0cc86410ca607740eb81870f4e1b7a0c3c5890332043c1c48019004e061c0e680110bda5d3407294ed0002183c281946f0a791f6e2ee8e7c8dbf0eb418a41878bca16240c7810f0c9219040ec8019004200ac32981d70142097436886df0c0e140c29e841509d620bc00087dd28de213441281ad030d1b7e4f68a030b262762272c80707ae4bf2198c38913a106660c7831d07120da20c7c38913a20c741b18a03031e13944de86df03b6043c1e781dd100e0e5c1c486410042194c0eb8027037a06643d48841020e53e4198974f0ec21fd448d92248dbf0c741b18a03031e0e240de883a89cb0c741b18a03031e0f3c1a581d903b60774ac582c3035a1c841a487b310460f8c46592bf09ca0ee450844e5903628420c7c34b0c82194c272818f0f521b7c1db83db11961f941c4810f031e190432987a90dbe0edc1ed88cb258a073400c80270fb60654072819925fa1744807862d295e23723edc3b72ea22a2c1db975103ae2bd43ca891b25b91b7e0ed81dd03ae286450f8a3d0f2a0f8c80788cd072e4b2c0cc891b273913961a583b107a20f3436f96f711964b144d98a112ee6270a1a0c27b10ed0c764ec986106fe1abc1c489d1140626f41cd84e5127a27d42cd8341063a1ecc3ed89cd06a6643caee87fc8fb71ecc0ec81dd067e1f5c1d88a11114262ba1a0d86100320084050812b03b624ecac581830682270c3ed89b29277166c1cd89cd321e234c479893b0c390d060b481d903ba060c1a089b30762622c30f493db0c2006401081c701411f6e3eb8a111032278a18ec1d9068a0c744e644e59406006401080a10c9200ac32989ed09ca07040c489b30fb627343f083530f7a05c48bc44e5940627b42c98019004202842d589f509ca24ee26289e28b8f17e41d19924863b24ec2e3831d22c5171e19285c7236d24ee8f485c722e10e261f48388926f1cbc079962c9267280cacd89f491cf24cc543438987121fd41c486410ca6239c3d4900e8713239c1c483ed126d24e63dd8aac926f07740eb830d02c65e5249ac81f0ea2186a499c79515c9249655686f71551246e87c8283235124468759069046243a2473c1db03ba0fae1f5839691bb237458a8a930f322bfa46ec8dd151e1e4c54848dd8f2a1e7457e48c1892e0a6a45fd5b1256a2602448c715313921ee1a683e2909f5d4454e47db8c92076432981dd067e0d141e887da909b192401093550b0520062ee98da8ff3181439547f59406271c3ca8a0a8fdf17e430286031e3d1fb68e383e28fcb0edc962975114c11b7e1e883cf079a29c450c8a5501d63a6a343c9fd0dee282a33ac3cd04da0b1c1d7839705b20b6c31480cb01ba00b22ebc4c12b8d137639d882c88ef1a74a5c433b89be13742628bb48533083c9ba426984d2138c2658b2e84d32cdc103c4cd195d080630982012ae23282100c4cb09ae3262096c2c704020b02054c26d04d24aec0fa80a900020f24bef804f040e0a9419d812c84d302a4071868701520a64189867506760f24000826d2fbe1c5436f8268867702a41e4826d074a3d4c00092fd2fbe2a940e8826981ba081a054c00125c20f2496f826d074a4bf434397df2a664bbc14d86ed03e61fb420c822901ce03e418182690676162431687e510621c443b780a900222d445e28b9130d22f02054c0a90bf211dcb3f861906de0f141de891f2fc23a5223bc5d7033d02a605484771ad235b469d987f1a4911de40185dd0fea1fbc9598d391ad6351430c845d097e) (q (ReplayFast.packedGroup 6 0x2c41ca81bd03760f3c06e9719083e0574016822106921f5441d4507ae9a058c1d684d505220c32140c0b1079e0b4c18a804f052254840bc8a290a86057431d85c9005a09dc08081b68417025c0dc81bb165102beb1e8314812f0c140dc80af163e04640de81b9060a02bc04b83ad02c65d341ce83cf04161e2417f898911e62854600420b817a0b4cafd83150696077c179829107c60994b528bf2815f0464ba681b9075a06f40b1820b06ba0f8c46688d311464b2c47983cf05a60a0459a85dd05fe636c3c48b332bf60c5430791090a06000c179804f015e565c14880e485030e7405e83cf05a6004450a82ff0f1257ec18a81df05e6099414882851835082e08c81b9075a06f40b182d31672333c0af83e3304e21241a58cdd187e3b24293820b2a79057e46988f3142a32c208cccdb02be058c28381bd03720a043fe81192f020d741f188d3194a32cc47985db07c9057e1828c0a82335d340b1830505a60eb4700834b0ffa06f40dc828102be141c05e8cdb07c6232c46892bf10da0464291811f11bf1334659452381ce045488485228233048c08c84cd01ce53e48848f252c0a3c523fec1b916750a060088bc282bf06e40d68527065a5d3446f817905a6058c1d6804f062a1e943d1815f05021ff4162816d13cd057e1698163075a5d3446f8179009e0c5406e81b1037606f42f687e5052a09dca7486e902be260a46fd74d075a06ec0de80b10fc91ff6293834b0306148c2834527860a5d3416983ad09aa013406581788503424414045239992637c66d45078376320a182d74d02c60b4c1d6836315c20c34001972d016228b40bc815c850303340bc415f8f125d340dc83ad037606f40b185ed05a6140c28385270a4628b4700834b060a0a0400888df0ffa336c008815f0b22332246fcc810022057c2c88c7a82bf004405e815f01ce041cb2e88df14690a0659a8867242e28ac8d08b6b172e2e6c14085f30bba621430c4a2d85a60d8c57095f3005928ae59d85dd05fe39f44c483b511e62ddcc6d8b7a94530b4cafd831506c655fa50fd78108d12556136838505b20a7497d804f00591ec63d8895491af25cc2d988d68a6f14dcc064205877608141574a1183ce5e421fdc5e307f5282e1a9834f188d27e662b834d190127467308e671e621e747a749b980da10d4a2694452da526ce15f80af2fa926962ee95af2b35267e1dc839d2de617741ef87f10fee568cc57497387861334397938292bf176c1fd493f87da02a249ac39b315523a6133985c91cf15342a491729123234c47988cb257e0ee42fb85dd126a206a407c0fd05891e1e3e389628f031bd450f4689a2e645e42a491748c9f0ba432746758eee1fa4a77464f92be0792324c78727a6170c2e784a52ad9006600c86888c83006433a44a980322692068c01901a111be00c899e880b0064474401b8032006a1c4c01909510cf600c8fc68657006423743038032101212fc0190f0108be00c833c82f300640bc41fd80320caa0edc0190605076600c825e83af006411741d1803207f20b6c01903a104c600c816c8253006409840f1803204a2063c019018d027e00c80f0805b0064016402780d25152010c45d127d0066013822d03ae076400c802103b6027c32095de83b71924013822d07120db41d68649004e08b40ed838906da193c0e387e5a32a20ea327c6490712009c116836a8c93009c11681d903ae191c320c6490c821b5a272c72f1a050dfe01f897283bb0e64c55402783ae076c4dc8027075e0a6cc4e83fd03ba193c3b5837f07da0734272883a83bb07244e881dd145226e401383af13f26274376882f14161f9495e8a108fcb5d549d485e311cd07764dc802703b607740eb92bb07561bb4407834b06c628ac18a8789037a28b444883e31366232c46692bf25964ea43f24891912226e2516c82f145128ae4dc802703b60654977480f9372076c01392ef032a203a514c9b9004e193c514489186ce2742327c64f0c820ebc0718890945326e401381db03ae0ebc14d4233a32e08cc8eb823121b508ce11f823321251b1e3638848944b1bdc5124a2789961c9c07982b53005289626585dd2599057e41d815f06d5288e37f8a1f8bc6195250ec5f914052846c138a1093f3038c38889f894370ed450cc7951cf928562ee83e4941f180c0768f329407138cc8a49fd875646524fcc1db03ae0ebc15149f58a06168c2c049ed83d65c4a4f4d7370dda4cb2024c2610092096a19cc33906660e5a4f1c1d7005a09cc0929535044d276e16c963493b3012ca97495d8a8e51ea4a1c94312b925ce09e815491b71a64abd45218bba1e544b98916891b123424085210ba900de01b88da93af005c009818c90170f34b35826d0582086c405867493ab377c251410d821a467a405c3cd1012201c999880b04da0b0407a8aa10e1e4c124e6c35908fd1c7638e90f28abb17f42ae49bd873226f217dc3d105f50a4e00182928d7b110c35e46ab88921aaa4e3c38b1d4926ae039990891c3000c4704901800624022e6c1dd0b99153e2d1854e89bb0f5426e46cb878e1b2a245c5e5135502ce24580b2800f19cc00349c38e165d0a1bbc3bb2ee90ac61bb82b0937b0d34b2b49b79b4a2c1a4cdd7e52edd25a61c5978692c30e7cb7a49598cda546249fc5fb2fcd0aae1dd82aa927b19b4ad542f38006) (ReplayFast.packedGroup 6 0xe8c512492d83760f0a256cf530959241e1d099248f43133446b43c38786073235bd47d12861e82318c00b07460f142ee861b2706247448f92c5257e4b2c32c96fb318a204c3bb868d0cc21bc449643c399862ccc1e1863119922f9c2fc85dd0d6e331460184e31406186c60f892304da254c66395d10dda1bd4b9b8c9c8d6f17e42ee8cc5198e138c501861b183e247c9658917120e314233ec20f10ca039c871463187862ccc6648be71872196c66243fbaf4626843c481952a9e20321e1c3c31062332a1e1cb3307860fec7a08d530c623cf40858f0e8c6300447318d530c62390413683c911f63bec2f193e912fe245c79f4631940a354a1fdc3c316660fec318826d079227dc35b93e9123a19f235bc26d0bee355433e84e3123a247c95f92cb0d6e0dbc1d0881d1a2202a41b089ee8d6f58c44f48d348c631adc2ee86310cfa247496297730cb238d233ec5dd0bee285430d84e31e2118c6682867d1aa90fee1e18b330c6209b41e488fb141a2f9c9f4891d07f628547764a0d91f60f241368d591dfa4fa448e895e87870f0c6614a0590323c3a4fbcd591e8a042c78a46b79ab23914b8a8f448c632ccc6648be718725d8c31843c396660f0c1e48cc917ce307c1d1863127d229441c88c6707da5632318c91d142a32aa1e1cc3916660f0c3188cc719922f9c2ee977301d659fc43f95b90fd24b2c35b49ef9aae1eec68f46319c125f043188cf693cb07444aa450f8c061c9c07993952696175a00bc0170a1d06361d3919506c207640fa97a2828f051c0c649d387720e6c95b95b092df17744b749cfab524c743ee49c9876a4e3a0c6c07d031926d62659914933b0f0426580f3322525f6465891d12fe0f7c36f87f705fd25beb08931d1ce9242e1db988b27290c8e1e2880503264b1495f832310ed224616983631c150bc61ce959d256a643a121c26d079a4b845878f53154208740e8408983c2090c3f382f10112588a3c8c00b0c0a0f141cc83e111964afc40f881d0d1a4b1444687db1036224450b87910f36242a4b5c891304d242e257897c920f0d9c05448798d4e21e2450c01906f9104633d841090f34cbc218887580f653e23f5c3610151003eba785030c22003ca7c46358fae1372319c7e91021149e1db980e8a3b0ebc06b819e8017002c31a43f58c1e04c40db43f3a5d622821f8c0cd01be00b21f7d8f50941002e0058a0c86f753e4291807b016e076c083400b80160fbc4da81bb0372274c4ce89e5073a177440183f507e617d41f2891d123e24a446192cb10ae0decc0c83df0fee28121f7c5dd10060fd41f981930bf2230c465858d0bf2200c2ee819307e60fd4461891d07de267450a89e487df07144e9400b801618d450685dd07ea0fcc40285f711ca0dd431989b503760fc44e9437d8c1a140c1eb81312e9e06dc007d5850b0d002e0058a0d001e27ba18fc5f512dd003e5098635063e003c31a837d0fd626d42ee83ef122e262447981bb142a2ad21f7c51d0376200c2ee860d100e0fd41f98a85156e140c0b1974d156a02f42fa83e511ca0fbc48f837515664b2cbe795968a3b147448389852b520dd429385f503762ad23f5cabb037628e21bec37d14091f961eb87d7303d0df631a87eb06fa0d2c1a989cf0fae0f443f2887513911f960c189b486fb0df42fa87e511a623cc30e84df15811f961ce83d90c1a643c42487e50fae2a7a3f2c7e51082137453c47eb8bba0d64b3a89168f93137442046358fca27da319c3f507e6064c2fc88e48ab3142c0bd81592a090c7e2fc831e88f30e74c8743f18bba200c1fa83f311ca0dec9c6431f83260fcc1fa88030bba227c48f86de80171f944fb800b0bba28320b9ca5f0399003e4da81b91339002e3f289f707e20fd400590fd26322484843400b941a002c4e787e513ee17cc1fa83f1145615640b8831f136a06ec1be89d28017242c40187e513ee17cc1fa83f30632292c23c88030fca27dc31a800f00160fd431983f3034205cc0dd88790c3223944e9896b123e0dd41be87c925961fac4084a2b8fca28ac4fb4a4b8fca292c4fb490b9216281223cc9b5032623921bec5dd073a0df20c3c5dd030e245a1bec3f507e611fc1bd837d11c90fbe1f783f30bb6136423c4a4b87e20fd42f9931e94574c6449086188c2f012cafb44798c2e11e2485c90b06f628aa523c04b2741242e40283f507e20fcc2fe87b9121514761f783f50a39290e192940c9483118c04f4a3f8dda02f498b4a3d830a0d1251dd7570da127d630389f4946f1534b7d4a3580021752519c42926ae18e400984149463104c2088a2f802654e2516c04b00ea0282515c3f507e217f43dc8d612bb11f960de87e494530d4cc0747e58fca26d24c1c163259d1ff61ce96788fcb07244e983b7141a0e740e3899d07c2232c962975113c917263de83bd02e24e222dfc39d076e63a2293c5e10a4d14763c985e10a39149e1f783f507e6200c3c995a10b7d148e30795ca860b0e949e342b5856a03bc0758d42856b38e40768d0885030654bbe816684c707ac3678262844303bc1da84cd0bea0ad49c783e506e6586448e420b8f12631208cc1db036d025e0de83ad03761f940de820b0022025c08c83052e9a0eb40dd81630bda0a043c4822118ee177450a891f2596631460a4221875a17b40b1974d060a0a0416987a30f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aee1d7836d157629ac0cd97050a1207ac04f4abb853e0a8412294f2956f08141aa8dc30e3e2a541b48ab72e9e1da43b28aad311e35749214aadae9e1da430684dd0bde038cbc08aad152e05eca7c4ab785ee623cc5442f78fa61f341eb880701c65e0447d82f7152e09bca7c83f50ade011c8574a9b95765d9420f4a8986a631bc6328c6312430e742fa89ce90a30f5c30683af0f2e1f5c8848a6503060fee2968ac686ab370c54a8ad90ab20f5c30683af06aa5d3c399873707f61ffe150829f04de07d40f9809f026204941fa85092c910d5654a8dc315b20f5c411835507f702f406580e301ba0fd4073988f2cb90d563e987cd100e0ebcbb28019083e09c48da42f7958a0bda102ca95040a18341d7861306aa0d2c4fc8c5d0f2e1f5c8848f3503060d14420839113662b641504355840a32041aa871f0c26210454a83d707f602f406580e301ba2a2455b83f487f72a5456c83d7075e4bec1fd97811512187449088510ff61eccba7876924820a8414f836906da0e44122974a87f72a5ca7c910915360da40239101225e0444859435586aa394475b879d1d5d0d56a008e530f26393a155c6f50eb108163ff8ef9152a184c544861d123e4b2c102834b0fca210456c8c83190231741aa8bfb03ce0fec95d42058ffe2a2430e892110a2247445a88f711522a546e182d5040a320c63b8c7518f230bc2fa80ef0f264e64bff87fa840b2b6416a85590c1a3a7c7118ea70bea03bc9cc87210f2e5d3c0c88e6d0f660aac1028da3301a14dc53586c50f565dda56cc7090e1e006449dc7612e9d1ffe2ac8a9507ae183440383af0c26038cbc09091154e53e408c80e7157a21043888ac9301a0e5cbf88265024a1eac03c9667003207d449d87d70ffe0dac56c988d2102246a49dc34b311a24ec5fd47ff9242214448f92cb123a22a46418c77190231e46178bfb2b5213343c9836f0d6a1ffc11c82ae95b318741f284df1d2d2b5e00c858695ab0ee448e97eb125110065df8bb1175210042ca84d124c12b4e5a780d316892b46a968b2c959f2e545cd80d317012b362e1953a95972f343ce8b8694172a740e649f9941627e2564c3912e392b1e1698348958b1c4c385809e954b2a940164ac38bba17645df4ac191f6042255fc7d90fa24f32292c5ad0a4a11940784abdaf020564848978101c617bc1d7807b045e049423289af05461c4400084a189f21284b6d84a495775e0407197ae956f039cb2e46b58d6a187228fc7930a3d2ad627198f093370ebcb2c899a935f000cc2a46abaca21aac4d7925495670604098812501752a760658a9c955f137c26c8ec282330f4c08c4aad875e067c0b38053008e4dbc54b8824835f0ebc0bd8181035e06b40988337024a032cc2f48718c3a21c40914a9794e6009454b4aa9acda270a553c181035a04c4552c12529ed2a8e2ed85dd19492a7e27a8824820f17b4281807b020e02dc51a4a9b830205ec0928a9a953b03740984a9b82f60ebc09881670196067c2e280ba952709b45494a99a68a56149854a97a9a2059a54ac61310752a4e1d7979a94d7032c5354a9199ba165c6604a8f9962165c65445bf8b7e4afcb7d92c50c3e0bfcbaa87fd0eee198445d800c951b136464c4a8b873a62aa544c4cd09b23a62543c4cd09b23bca542c3552b912a0eaf2963b13452a065a28b47134a2d5253dcbaf09ae2f1a53cc5f5097e585a53bc7950f3a32f253ac21304b929ce00f801302cd29c6acd8c6694df120c27b4a6d85fa330a0a3c147058102261ad808894d7037401640098012211a47acf1d1d45229ea7c810302f10a2e1cd84e30bb6030c37c8a6b2e1216e423e88f510ae229c1454a6b8736247c49488a310ae0a2e145837906410a2e06186f9051529a639393fc94cb0d8c0f382d3232a2684af9984f04de056401646f38d661bcc3ae4a638bea03bc530c7270bad0e061cc838094bb0f34b104a5bafda5d523c1c3350f062c1252cc63d29d518862f386211469295ec2c8396949717e45254a558bba186c98e9610949717d469f48598bf2216433b4949898603b452546fb99920f0c52a8b33073a06f45f383b707c2232c962975119551bbe30283b70f02178c1ce86551cfa0f8437d86ef11964b1495f86592c0622bc3468777118b1cc44a488c4901320249bc42f7875e038cbc0839705ee0a8a31bc1e72575005e00b84168017002c31b48478016211a3c6c00b0f190036005800c918b002c46249038016240a4bdc00b12f5210e005884294ab31ec0e483c28f6b1bd426d938b0eb20dcc1b792d281c30f4c38883ab04da2a94a998f53154203840b697df0f69294e12b80a694974bcc4464a398f122032515c0eb023e21a443592c511de569cbf1492d8e4e03bc4a843c3998624b41e18b331992177463d839d1456331451c8c391956133450a891f12524b2c42b8a4b183e0c841f183b318ce331c1ac96df18a2025c65b4a4b875e284cc558cca9473177442488d311e60f946554a2b873a138c5158c39195617d44da9925265a307c64e86ed2e6528ae4f78caa944b165465b4a1384da0f4c403861109ba1cecbd4839726161e0c19a87e085ab09b41d783d3154a3d4ca89816d058e1ed40ac97df05aa17448424a0dae2e5ddc1b18190940b038cc0349f781e25e2a4f7c727044123e6b3788f92b6127a62fa8caa9287) (ReplayFast.packedGroup 6 0x9c41a189398fa2027a284c50912710496307812495fb081430984f4824b05ec0928afc96030d141a182d9042a033a506c60d07d20e9c32682612e2e07ac4c7863504322832577d32915dd08161028aff8c2616b257acbd715d703b461a420595ea08140718711053e55942514205804a2bd477c88310376623c1029209123a4b145754afdaf4a17442be4af981da44724edca6b032a05f60be89da95eb0cec57a4af78c1a20da57ad209151e1654077911c95e7038c4124af1a68212a2559c07526c22aca577cf99095124e63e8893889530984254825895db098412c867329552bae54898130cb22a3a506ca0d0b0d2ba631d81fe846b42748ef8235237d2b9ec4991dc95cb555c2be4adf80f201bc1304adb83d2096a56cc26d074e575498b4acf98b63a74622497397ea30344b98c0095970fb40124abd97ea301c9f88c0095770f2413683a7262e19e42588714956f564414f4ab384b607a40504a9781d603bc5f14595986e1654618446784e200b42338a96955b2fd442c8bd28cf30a8433c829a954b202456245d18ba2534c1cb4a97805a29ac05d4a1f8bba176c7194a0d8a12534cbf8809e93f305f4092833893371b3caf8497781de03ac6a244b788b2113485b441b883612da4b8c0f3154d240616289010ee5235e0c2817d019d233e138809e90a309c4bd3484f87565caa31ac8230c691ffe281857d00fe50ba3d5cd3d1a8e5b7c6a24205840a187238fc69d0b051b163c98e7c8d534ad442446359386006225bc5f508ba12fc25b457b8fae0d1229bc60d0c69148e6878d1511ae33fa290cd451ad6235c685420587ca081430d44ab873a213a254c6730da10cee266833b09c63b2a1aacb8306a9100626c885886ab2b2c5de40cf954a033c016431b8636132c25f8bac86372ed426b8baa835f17e42fa8b4c82b3473418d923a820f201c13688ce816f0edc99a40258c2607346e18a95004a201c30685030bda1754b8083af07ae2b6405b972502c65d34065835508d102de54a80250c26370c05b87d70f6618341eb8ad9100e140c2f685d52e0206bc50f852306f60da42c49113020e038cbc088fb155214c40c880190946098c0ac837d8ee247020accb5d0a422d9a083d701075e041c37284f504da0404161877312020a7205bc60d100e140c2f685d52e020df405b8a1e804b184c0e686130b5a2a546e1857b004a12a456c81af0c26208c0ac84010d8a13d43b9440189521f4c16a885115b2151c29b836b032253e48908ba10c2613d44cd9113080210b459c8b310f2646348ea924931924364942831b046a2ac2254c2d50ab2214456c83d70c1a201c1d7974f0e6e1ccc3b287ff032a066c53585090f56027c50681f506d6268495d4025835e2e8454a8dc30af61c7c59c8b8313f200943d987d70ad60dec1b492370ff6208c4b8897724a24b2c4798acf05fe18742558bb8804b1c7c56c94f907ae183440383af09ba5d3c0128a970e6e1ccc3b487652f021aa455d8345068601e4296839109511aa61bd8369032249048e4917724a60c9435449f98e3e2ab43eb89f8955b0dec1b49248953b039c5534a0baeb22ca2290c52116d115ee0d78a950c26370c5d081cd075e05ec54e818115b215ec150829f00a604922bdcad903062a740bd8a0b0b8617144478ab3156e16b438f818306f60da40c08aad0af648cc896924910462e0c92384b5176d2ade0f9980d2e3d2ab6306974f29be15f2505c3af1416067a553c5f9300127e64fc8582951309c415049f9ae9e5614a7c49b3a19a43443a790ce8dcb1b94adb41af8c2606bc0e6437b951227e20d7c1af152a184c1bd85890a47183440385030bda1754b808841143e02dc0d6837d0a461f4c216437b875e2a5430681af07ae26cc40385030bda1754b80861310820dec50f80b706fa11a43eb863b2fe24fe4b17942c943f2b641eb83af29f20fd454e826f0541041e1d78503020e009405b81ad0b0e5e64bf8846886f72a5456c83d7035e26cc403860d0a0617b42ea970101c65e04554846502b603c4098837d07ea444c1bd800500f21f5c00c84a306d2098c25e861d1252215c50f8a9b95120f8a50fc369143d27e64fc8c5c943f1dc48e08bfa93672a54403860d0a0617b42ea9701075e184cb9281632e9a073406583d7143e02cc1aac63b2fe21054b6b8542840b17e495985971a7906be30981cd06aa0814be189b3040a5f0c0d78ef9151e629c1f24355840a5f0c0d78ef91b862a5430981cd05aa214454783e51252215c1aa83e2835f370c47d9781040a162454a8613039a056454b8aad29f206bc0298a0482b307341eb87112f02038c30688072122056455394f9157a160c3e687d315350cbe271832e951327e455b43559512336c4248c3e85ef06140be802c840b184c0e6820506aa26cc17b4ab798da0d6462249b3952a27e41a5860d075e184c4208ad9156e31b43cb87d72212060c4d94ab786b23134627892118b10bde1aa8a9507ae18344038613156e210456c82f70f2e1f5c88481830e661cdc3b487650e762ab40128a87157616b491d42f78c262a541aa8ab710820da417b974f155a1da454391dc85ef2a541aa83690c26081455b884105ee2a1cc544ab786aa2a541eb860d100e0ebc6e18ad9156e1e5c3eb910903061ccc39b87650e76009455d89b39e6a0d141c889b30541)) (q (ReplayFast.packedGroup 6 0x20c19a83c904da0e9c1f680a9040a09049ef863f2fde039cbcf842b111e01e498b829b15b20a4c1248213048e5e642e5876f311e5c1c9aa86ab0b06162430e891d258a3224325888d26e239ea325d8431a2d172e19a80908a47176cb734241840a020c01283ed01520cd413683a70c26172c120979f08560b7c31e93070ec21d9498b829d26fe2b7c0ff42418c26009404183350e42623c1f680a9079209b41d38473106e1d843b487350eca4c5c14e89ab23ba482c5518241159e148c07ac26d042227b453582dd01e917360858c888b97150c39c88368a870f2413683a728b20e5c3a0876115410cd601280830c1a150c19a87970e7e17061e4826d074e20245629736866b150c0128831100e020c1e4826d074e184c1f680a9020e1744b9985ef2f02038c385852b132a58bc140829b08ca29bc4d180f12e060cd41088aec8a8700943068083079209b41d381070a8616563cb87d710120b640fe867907da29ac10d8a3c8ac70afc1a24543804a0e9c04181071062183440383c904da0fb405485d1040a14ec21582df2f3218f432589a30e2a066c98b453ba7be066c55d45338e2220da298c2db043a2792295c8070f3d14963368e8e84c7517c131452398120d3c5fc433f906e0cee3068796844b55b4c5d40838236020a102c1bb0049020e04180a7004a184c10284f9106213d438884bd07d20fb404183a701c61654150829f0a0617ac1c8826f06760df411d97812e4a55cc0788ddf044a14ec03e83430b121ecc30e891d0a46247a11dd109304a0fd2102c825004a0fb404180e3311e47741028ae70482482c34f86d70ce6467c11d909a840b0094102883101060cee48d8972840b184c41b8025067e0cec1f691dd01061b649058241104a000430980e3040a6114a7c92090c3a15bc2d6891d134623dcab585630a561aac6d48da71b62298c6bd433f804a020c19f874706760fb48ee86d92416090455e433f867600941f6808323ba1b649058241040a6114a7c856d24110906120909a840b246c556412583d2611a041c083023700940dd81088107009408d833f0e224e5c41882050bd6020c1f4861301c60284c06801d00e201d41fa9781024a162429884a3094e12f42e5861d2cce247448f87b30a474b149658522824b01d40398071024a160c2f895f90f6612f43b485cd223e1baa19fc11b0106081430985eb0a06038c27c8af715520cd62f58af7052200042819781136214c429284a300ea20dc3898ad68523140c29982908237020c10280251596046c2e0850307d20e9c19a85ed2e02028410a8a7d067e266c1a28391082a2afc3bf87090a86065415045c18236020c102802515960e9c30983352e02028410a83450a431f5c41b4335962a26c4bb6411b81060214102802507d22b2c1d38613066a20c42e085890e3217b4b8080a100e601d44cd87d10376159cc4784f50c3a247448f8923258a4b2c436811b02c614844678b0d222a2234710411b833e02f408d88cf03ce213c3b5825a919f14845758b0c8fa35c0420a85ed0a0606dc2c387b30fa2150c0b188cf0bee235cb7d98811039235e4c88997259622144798af11c4e1872467caaf0c3a247448f92c5257e4b2c5788b088fa347949fc86cd14211c6610280832e024e822e0c5032e020284038807300ea04944cd85830b82105429e853b02c64fe2299c04b008e14f219ac083040a140c01283e915960e9c3098837100e183402293a10142007400f80750bda161c2ea87cd08d21b8438c97f085230494050426395121d12092c07100ea572a022c045002607a44c7829f2f562ada041c02507d22b2c3098083024a2bf43888263272e235c58087d916065cda092c08301c6020c30980251596081414883350ed2270c3b8971704c212f43888aa115de098c41883e9074e0a841c8826f07ea04942c4861d123a247cbc080f1258a4b2c2998219279a4f4c3d985238a421bac2fc8b0c8a4319dc29085232c72351c3d08d6c824b4ca401283e9074e60cc09295cb0b0617c43d985cd8b9a1bae58885dd1881173629f885901d61774adc8eeb0b363d5219acaf301050a4607184f91049020e102802507d22b2c1d3861315c62c4c54f8b150522276c10a83450ad6020a148c00104c60a4410b93450b061f4446783348523098c53e834504c20964576833f27f21dac48782910b9a63d43754b1389f620945898836962b06144ed4b138c1a1e5c4ed821515d92c4630d891d257e2c2229fcbf104571e845f14125a652140c115807d0afa4d0409285c10c8a4cf43d4853e95c7184c27a8ae2961b343467f96391a152c265eb96fb18852bc633b98432af235b468a96391ad52b8e012882515962b8c1318aef082a20c410285030bda06ec0ca853d0b12623c30e8aa3123a4b145788859186a4dc46164af1b1a21482577c01303d21934c48825895c7081401283e915960e9c30984fb15de20945788b070bda065406580010a0620dc30685d52cce02cc23487cd0c765fc420a96e115c52c1e583883695e3004c0f48af10c9a1a7c12c4b078c1a5da4582c2612eae12a257ec837152318343cb87d71522235c5804a9183d24e5cc90945e840b2a4457e82050c26038c29a8711272e60340508a732f012a4657e8025160a20c42cac61301c616b4c198595151e1e845484b05840a184c27c4b038722) (q (ReplayFast.packedGroup 6 0x5522bec3b318d5134695a959a804b134464c84d1004a131464344d1804a134425f8c888ac717741ce847e8ac332642668b2c8a87584460a453b98ea12fc63b45338dea5d52291c0d72e9914860be80d089f703cc659447390323262233c399322d0096239802508ce17e450f861b1252215c48f92cb186631041ce8a551022303c3c48c3f0ffa0d2c1ce8307321e0d746158c2d2e422fd2233c02508e6119c50b8ca488cf11cc01285db300603cc50b8cb281eb32cc23c8cb0804b03d45f080f517ae11cc07a8bef05e600945ea42f3876a119a012cbed17de00945f185db0bea39d4179891f17ca4b2c06b96392e9a2f62260c39b139112ae2fa8be288e730bc07a8c7518ee2f742ed8367878225c2015d2cb00550cfe52a96110dfe16e4ac9421998ea320c52a8c1481eb03d461980f506ce0ed464c8aa30956329207ac33f0432303c61a80f51881086619f8367076a086460d8cb308cf1bfc40d42198bb617d473a892910ae08621fbc92910ae306c1bec3b506410b76307879722121c8416e436798ea320c63b85f514aa305419fc1b900490c6e1a9959b256a0e6c4c042f3adbe4c7453c42dd81ce18a214ec5f707ed0a4e62e87bb1901091e2ed886b10da23bc4919624845317745454219876a21241908c2683e332cc64c97311835049649a8cb481eb17d452a40a983e21a04025825c8107096ca948260809f09b416e4045824a011447d8025024a20c40228083009e02a40dd87eb07922cf4bcf8b1d161e439c10d937f15b102a61e483a704da2024149404f804a011449f802501060114092804f01ce20c40dd976b16762cf454083c515a22a9a027c831079209b41d393df08e61cd439c87610a864c5c14e804f05e602a2027c26d053a013c07a979d0451081630687970fae158a092c025008a24fc3098837040a0094022860d0f2e1cfc2e082050c1a1e5c01280830c2601140928219035e140c18d976b0c36247448f92c525960cfc40383c907da19f4b80819b15b1086641b800f83061f5c00742058c2620dc1028125004a01142f58503079209b41d383ed020e14acb80978101c61194a1f8ad901e21914b778211095108160128083008a081418d812504322c7459685231679086630688070a060e9c08385ed0a7614ac21586e52f32268a092c025008a24fc0128045079209b41d38613106e183408385950c2620dc01283a7008a020c5d08205035e2cbc5618b390c32247c96581250996041c5c1860d100e0f2413685d10432039c9ef847310464cfc2c39493019e14ea10ccac30c3a247c9658219154e0dbc1de8811172501160128045010620c41028b23048e2cf219fcb55168a58e45ab42d986fa2b9a138c69d0af9091e58e823b90322cba0b2d63302c908665698b56842f4ab495241eb96f603cc5db415996f64e545db4045808a00943098159004a0fb40228083042e1b640f5421796ca2d6c5b08b69133a06ec59f41eb814e47020acc159106d059688492d5047505661d3860d15061e5c3eb86a52f92089c13887450082004c5744125970a245c5e4411b94d60654b1a4045823601140128613024a056410a81650142011cbc04165906e0d941e38a9082b3049402280250c260564039941727c202844d18533272d05663098837004a0fa45658125265201143069769131e283410c8164824b184c01280451596049441b83e90c1a0564bab87d315b6268c35180a103d301c4b33415982b2096c0b2c6d101c614920acc3a703d618d44d180e304c504960128acb07d202443068b04808b08140848159004a0e9c02281e9042e085412382710676020c10281af13ce00940228365078e0e9cbb580a10982186c0928165123a0e44328958d16a507a63098159004a01141b283a70a4250e41a281252741056601283a7008a184c0ac821703d20cfc138c2710e8907a610a8217074e0d941e3800303d607a44fc8b03066a0e5c04f82d908cd0566012804506ca081412c826103d607a4041861309f6279c20a9309068a1934aab98c0808b08140848acb0106184c1b38045282e091c127983b0c72190c27b831b02b113065bc8b4316ea5c3c5bf416597962eec5ac850f1765056638a93e3166d01163098837040a0d9c0b286130106009456584fb13ce0fa455983a70c1a61d4b3380452882028400e801f02b216b42b085ed0a5611a4bf886e12dc25e620acc64b230205645b84367810608140d784c10c260d9c41b464d974a2e745b98b9f0a1e2d221b3c613004a2b2c35583e92652020c306898f2cce08643e68367261224f45968b371676241c5924367803e0fa41d3864d06ce07acbcc97f127991aae1f48b0689832b2c1028aed0106184c27b8b2d166e2c8c58e84c1165d192e90c913a8c8325dc71d80ed1a1518a62fa95c68b971b3c04f44258d2e10921b3c3672e2d14c66318cb12b3632d2138c2712f610cd61e3880885bb086c2988396819f09b4a92826d0db608440fe82dd019d090630688230b0d020e041826d0c260cd412085332e6d0906012808304da0e9c1e4824110120fb405481bb05265e7c2e582bf041e5fbc56c45cb804a020c120826d074e0f2440482930b9606ec1f6863f0ec21da43b2816d262e0a744cd867f26fe5bbc03d988f23821aac5fe429387920e9c9ef84730c52086c4ed424988e6086c3204241804a) (ReplayFast.packedGroup 6 0x2c9a19fcb2f051632ba10cc1f108fa049407a85db043217d4349891f11de06ec63f8b290df25d1a10cc1f108fa2cbc061833f196505ae0f8812508fa176c0b58935167a0a2c66c41f188fa049402280f50bb6308c60d92b1123e4b2c0dd85bf182905be63b8b292fb6320a092c47d008a05bc092883108f217d459781f118ed04960b785db02d608641cd81250bea24d420d8c70843305ac0b7847d008a176c6098c29302e1eec612416b88fa0114290816b043105be23e80f50bb60094884853701ce14ec0b781250bea1a4c491886d126a5d1459e416f830601141e985db164230a460d895f100a17dcc0b845d123a1ecc47b816f09fa230c1ba98aa8a7703d488480e7004a14dc23e80450a422ca46428c1512be030cb2d4521837603d223ec1b901e9117e1d9878088370ecc9c7416f8c1e06dc2c380e7083505ae2fa85f71d5503d607a816f17ba05ac0228b1d17aa5cc45f7416b81ea05ac5f5816f17ba2f8c5f785f502fb0e74c92416b82d603d40128bed02de2f7429b8bdb06a60ecc5f785212bde1bfc5ea416b81ea05bc5f88bef17ba05ac114416f81ea05bc41881c5008a2c745ea8bef17d6030c26b833e82df03d45f885f7038a011458e8bd50f3e2fba0b5c4bf17c505860b089a912e103d607a853b02fa176c37585f90c36248c4a9886d123e4b2c47788a3008a1cd438c88bb123625cc52a95d11676282463780c30d7605bc0b5828908fa11ec09184d308be010c42349738bf2186c48e92c5008a2c8460993711835246e66d9915184922ee19d87210eb11b0e9be8f2f058916fe2998c268a7703d40e28dc281eb00940be85f9106214dc07a804510d611e207ac17d004a14dc41885f90a4211e425f8cb3183658444c588570a7603d4631453b906214ea23cc5db0c360864494885708f229541cd8cdb321e31ba23ccc27184a11e46094521804a183426e87d30f9a25ca27bc949196505f630984f7039a13dc0be85f90bb614846428cd92e12247c965853319bd14860be820102fa16fc48e92bf1252215c1e284f70a421b0caff88bb257e57fc60d48bb864231da405c34b056e304a361c92910ae0f14611832118fd14860be84f70b7e2474962888d01ce009495f88af0e424ccc1c1891f2596176c2a380d725f61bb436195ff0a411b0e66b975518fd13de0be85f90bb6071402286eb0c3613dc48f8cd9167a30a447786f90186279227bc17d038a011401285f90bb6184c30d891d123e13dc96592bf0e361cd4aff871913b60fb491f88bb18c516fe2fc85db0402186a0bec6c302fa5b62290c3c5154e17e430d891d258a2634031892910ae247c96596e3270632cc2df8c7682fb1b0c2fc802502fa321448d8cdd19be0edc48e891f12520e7496292cb10ae643c0d4961118e2039c4058c2882fb009436185db133609e429085f90a8e184c30d89ed02fa24724cdc6c30bb627e425f8c1b097e1b0c01285f9133632cc6588c7705e2318a4fcc3c50bf200942a3861b27065b8c553891d123e24a496292cb10ae263403189ed1cfe08642df8c2693db0f1455385f90c362474962898d00c624a442b891f25965b8c9c182930b7e336c3dd8c6e8d87071436149e5ac1e32d2361c0450bf21b0c59e8cdf18521e7e26c8a548d87011401285f90bb61e7c4358a5516761b0c659479f878a176c5908c27184a13644af96e3123a247c3dd92cb1826245c4f282b68a4312fc65996110dfe0e8c4bf80670f3e148454749e586c230424efc7393045276e1f682b693b30f349e349c9875e035c97d89b50e29087e10f82c4936b0ebc13680d70cf10ff613683fc935f0f341d7826d01ae4bec33c880903a205b4bf949ab82c226a60ad80f901f600b24cdc3cd075e09b44bb8b0f07fa03e4001804e931f25fcb084977879a0ebc13680d713d6202433c812c92e707444f54971879a0b14b32821b01e10c26b75830907f905f695f96fb0f6622bc39092c5131a05a444680e7032e0f3429082b70436083c9f4966506da0e1c117817d01a2067c2d68acc8a430f342f692c5257e4fa40cb838704e6086c0788521033d250e1d98320927b254cae8491b8d2632d246bd3e91bc923263938942911f176c47988c92c491e7e60d8cb313be14c23cbc59b0c2900963cf8c33154600923bcc4e30ef2101a012c7970f3e00942b08b2d10b2223a467c3a3139d223e0dd8be08f3f1e5c3cf886b89b22b423e8c4bf18691ebe25f8cb08f3f1e7c3e887af0186310419fc5db067d1ebe3e8879f0f2e00943d78b7c8fa31e7c3cb8045181d1e7e2ed80250f2e1e7c42c87d12c6e213e0dd8bee8fa31e7c02285db10b206ec5ea47b1984a165c60e479f8f3e2cec3d7ca550bf206ec58e479f808a2c823cbc1c500491dfeb088c1a8e8f2fbcb088bd48e8b2fb42cd8bde8333483c0cc911c8dd31ba4234409d813a04e239acc232c22335a38cc6f50df2309a385cc310b3630fa374c6e9072d1c26a568c930b2e322a375c4d709b22cda355c3ab14c90cbe1978a7a8d27176c73a459d89c6167211ec3ed047916562e785948d0308e47464309861226ba328c3ab159119362c586928c9717d44da463587b21ec2283c3910a0d0c161e3830486670ccc99f4629808a1bea2e8c26d2b15171612589d885330f3414c45c180ee51ca2cec5f90b3916e61db87ae8b2b17144d44155807e)))) (q (q (ReplayFast.packedGroup 6 0xe7435880fd00460a943908cd3195a0ee430081f712ea562cb5746b198fa33445f483b7135e07da291c09b199e31f4610839b19a2178cb08897f1316215cc878c69079a06e45f483010ffa314c1a596af075a0a6416982b7041e516466981d903de1b3c12d41f7999e31f463481f70a460c743ca8c52813706e463e8c3b076a333c5f486b1184233442f1830118a6026c291cccf18fa07dcc0785231971026e6678c7d01ae5d3404d8cb92d5e603a358cc7d18760ed45118cd08a1f076441644db86ba06f45e9447d985e0bb640c8c7685c7105400a801301010b26931928d089e4332155c471027d0a26c58872d059104fe35180f5a68a0b12060ccdd06ba303205fcc2f187e0d745fa400981ea11f46668c9f19a21bd4004871b184258444c388a5038a0fb459a80110186314c87b828923c606541719152801311f46688c9f199a03d43588b350022314c9eb897f0012334c0dd83e917d25c5461d826d27d1002623e8c9f199a1ac459a8cd10dea004462993d7130e23c42f18009017a583c656400988fa03d40dd8be907da327c66686b1166a136c66886f50022314c9eb898712a6333cae88c050f2a21b44c288b312fe4b141d083a71006178c00480bf1876143c155973d18d21c8419d8cc2817f33443ca83a104da041c9b78679059a077c38a82ed0e7a0d3ca018c688013064c26d95d1258a0e9c4f99317054230ec13280eb14560f0443b84d30242068c06080bf027e0022358c1c501e91a4e3ca835b23cd143e18c834f059e256417681df156d11f60e480f486a303c462740f588fa03d46418cd106a21aec66b81c7167632941db850f184e030cc028cb28a1f071c59d8ca519ae336c4038cb30a1e180c0768c410fda4b841ac8c5886a3335c64181c706a1108e35886b908450d4635d8b3b194a31bc1a88c2701865f746594351994a2cec26d8351194a31042878cb286a30ebc63783b306a24b14327d751196503d607a88408a270ed436440f588fa144c0e380f488bf4b149ca8cae81eb117c5968669073a0edc07a83e08baf0ebc083445f900e117c59b869318d60f4466a864f2e62308c2f1839d076e0c0462a82d325be30f43958e7d0d8a17fc3c485d719751a4e3278cd50766178c1ce8353321e603c18e88cb19761e243ca92c518aa38742ebc9831989117e1ce96311316215c42485d708be1e9c34987b5837a2f5a3d3c7192e621e7e0de8bd48d27175c3498719837a2c72349c26d073a58c44c588572b860f8c390940313fa18d222fc1bd08be2f6a2ebc3b70f01144e23e8c7d038e31fc63a86f50bc62ca426d8693182a144c0de8bdd1902175c61780eb14561ed405e872106761becb9e887f25964f5c4068c470f265d3463c45d7875e136c37a880704da276462393d712fe261c47b89532ba22fec2e8940301ce1c8463b86030bad1a4e0b78c748a27246463f8b2918ba0ef428992c526e231da289c19309b61bd42f1880311da25fc9eb880d188e31dc301845d2ea2583caf4887f017a227cba6851318f111f623e8cd3190a329c66c8cdf0f020edc319c1bd17e111f6319847d19a2071c34986bb837a2fba349cb3b0b7f042c659435184da21a4465894f06a221ec1f18c0b18b20d2c0f392ef2e2602f437681230eba0214357971688fb18cc2df847d18fa2464594810b18ed11f623e86328cd306f45f045bf8b7e071c63e45bf8c6616fc0e38c9e8c67328466681c7166e18cc327c1bd17d518ce66b8c7f13f6269c377447d873a16fc23e41c183822f722dfc6f50bc60ee432a4587999215f666f97f918dd1586334864e824f1774baa40d1ae9a049c162964d0436141c068832d02b914ee1b282148a43138c5a544d187424cb21e7c1c50df5013e1e783af04da013a23cc4d7322d100e1b18a7c87f71d5c1174367afa65d32152c73b004509be01286fa842b0f2c33e40c7900e0f54bef826d0756281caf180f9018e5a5c20141f5897e0d9a0f9c1e7100e0eacb96826f07a20b4cbf881f503e607640bc974f07f653e20c6c3d1100e0eac169839704de5fc41b0984f031a127c020807d26e907460798ea28137035c1b181e725de2684137822f01360854afe40cb85a60d8c57081792df1013e02788090e1e07440b69840809f09b41e783af25f62a84065804f072e0b0408089548433010436588ff00fa4fdc6b141f1843a18fa092d59f1a02615c69140f591964b14b768c98804b03d410c8045183200940f88ca0804b03d40928c750432011460c839b165a11e4012853719463184652990f11a623cc50a8c9884332a8c23c8219040203d40928c75004a06e45f085f9076e600c30d80e71252215c1908c19136a25dcb008c61054a21ec6254219804a11e407a812518ea14dc0dc8ca318c22a8c6528be104320d4c1ce85f908fe166c643447da572326223cc0f5194e03d40928c75154632946518375873a0ee42fb96f3133e25f446692bf259618ccc57433f84e60e1c2f6819f12e203ec07842dd8a6e2102145c4d1321d08661d983b71a31049609280f5194207140228c1903e332943258c98824b03d409281c50ac105ae3d3891e824b06ec41880f5194e03d40e280450e9a009415385f713ba2f846528c190c622cb207ac47d10d6049423e80f503e205ac10c833f0bea1a4c48e892911ee215c16e8375051615f419043759286) (q (ReplayFast.packedGroup 6 0x156430786130a06058cba680cd07e2000409886e72b2e118c3d187a5013e109cb3387d319bd0c6e1da87a1063618a402285392e4a19a229ccaa30a72336c01585a486371e8432a831b0cd114e69c88375150d0c6e04b831b29da14e218dccdb184e0c6c63746558f42009432a8669951e14e465946558c1e1e841da850302c6025cba680012b2e1e243ed8f211d060c6c6ff46538f8e5b8a31bc3b90bba14e4114858b09b20e742f983e11cfa206c46592bf0cc2590440f87bf0d6d18061cd8c268bff1c44c1645fdadfa24a218ec5f707660e742ee95ef1d0a0c744ba86611196234c36e92bf11e662bc1f287770f8a2312291c3e51899147e27780db0e22275446e427b84f643b2289c7d50f9e04a427244ff8782575a074c2cf073e233407488b1283503a640188cb119a21dc96580e889ef13bc96442f1a80e0bc2272c4a326ee102c52044a7894e12de27284b705911396223845308aa42ea26dd0cd30a6110486044a7b196432a23ec055082908e686b92a10472474a15ec79505790c3e67c830f1a250f6e073817929f104fe09f935486e70d84169988d0da64e4c34d86ca868b140c295432787da4662187c1e119d10bc69fd9629094d0bb6a44834885270e4416b812c83ab0d64bfe41d383a6075443b4243952e2bd20fbc7c718d9070627f851e81370ee442295d880171e4c27f96148013002c04d88350011030e61a8c2d26e22c8a060cc250f72307a015ccdb0f723322005c09b0012030c0e0800b18ea4cec641882f190a32040e38b290bc600ac14995b901da31da015c26d079a235c1218c468017002c4178ca7194a19a4651860505e23184a1a802a8017071c0fb80c1001623f419382ed038e07dc060800b0bc60ee41ce804f09b6603cc448a1912560c3a176c1c703ee0304005871905da23f4193c1bd064e2f6a176c3b904da500cac5872101ce56cc0de8be280170a9c302800b00560d1417882ec868b2c9c4e586ee805709b41e693e911960d143fe400b87720e742f1826d04f250d40158b39140232c463684c301da1174bf695ad30325d5439486ed001618dc62b402ba86a18141ce826d06020bc41ed8c4518c65bb431b802b10fd03060fb85e3105e2cf465a863319ba5bb4180887f258a316c96588cb30325d543fe87890dda0d2c4d680c083ef20bc59d8cb30986117435d8cdf07722cec0fb80ed0e4256b21a2c63504870eac121430f8f120c3a193c5e307720bc41a9831d0bfa603c3c48795061f0dcc37d42ed9672280437741f784da337c66d81f718de0f34a1a93e91816232c2bb41f78c0a0edc3dd83532b72580c073899313320b1445b8857040622f419341c1813600240e08ca5193230cc63a884911964afcad8882f194d070604d800903ee07045948c2f18ee20bc47c8c84855f0bb464241c1838220bc135c47d190907de04d8009018609ac0fb82af061e1ed418788fd068a0c3c2f1884911964afc1dc98890f12286436295d90df606f41b9cbd913062f921a2c6bb061f0c3c4e08c410dde2c8a187c30f134e08ea187cb3b19b6302c075835d1d350abe0fb82af07721aec2f198890caa1e2437681bd17da28643628bd92eba2f92157c3b90c0a0abc6208c3f1646178c18082f1185630b41d581e705a60d8c1878789303225fc962975118690abe15785e3073a269cb7f8b39122e5b7c4098811164a2cc4376975e855f18141dc8b3b19b603acbb983af2b723a6c441872b0f661eec1a5835911560dcc6378c59055e0b4c0f38203061a0d144d8825883ef13dc27281f70a260e742f183b7105e1cac73e8cdd0bfe1e243c987950df633044c18c5a8a271b1c59744f7905e18ca272c82f188507de4178cde83af2064658416f83ae6032061c09b001207dc0618c19194631d44178ca707720c8446592bf2bb2327430388cd25963294b6f8c9b0b46140cb8686688187030c60a81c702dd030e0e3882f018630a46138b21054e26ec377879e8187071c41784e5038e0ee419088cd2596584459d80c3037a13dc5f744e5967a5cc466f43db87b6232c9ee990f164a224459343dba58a4afcb7d81970f76083c59342ab91964b14b768cb4854b0aac21441f78136002413581f7183231d4619882f054907de41781f7181e2c8c0618c43186a25243da41f7905e07dc6428b29182a23a463b41f7905e0f6c0fb8c291642269c3cf43db837a20bc1ed8c2917aa2c84bb9888310a659bc60d43db905e0f6c1cd8cdf0ff22fba1edc82f167a2c742728b2e86470d4c43742a5994e274c64c426b838e026a056d2c5272a31da04dc009193e026c056826b19a2071459a83231062334c6678cad0022314c2f1891712fe4afcad282a48647002404d80ad04d6334464f85e3038a2cd40088c5304da0f245f4883119a6235c667426b813606ec64f8c3b013600245f4826b166a20c466997731106214cb378cac84d7071404d40ad813602b46298011038a2cd2056c09b193e308466881c5166a333c3ca8815130e23c4bdb8cac80170e74153834d10f6194c4658203258a0c8c4de888d015a1f14135800a83ef178c289409b98fa327c0048ccf01362cd40088c5303ee33442f183010f2a5cc45f4833118420a960278c6883ef31f46678009193e026c59a801118a60d641cc8c3b076a0f6c46692cb2e36334204dcc7d0136148c1368cd10bc6) (ReplayFast.packedGroup 6 0x247c9658f071e265b7c78a44618bba176479541d184ce0f0c05f86fb07822b747568eb50bb20744b3f4423977220645e8441f9966206466f43f78bba176421188191e75099e309826710750c2e07980eb1771099e01080bf04ce0f0c20f86130616030c22f83f70f62242c547445f8bba176465f43f78bf2594c30c80f307ed107e54a83c304ce02fc01086130186107c185c30b0c51107e75883c10bf2107c07997c32cfd107e7538ea91d42233c6f043c384ce02fc01083c30df634ac56e8d571a96620c2ec8a4b0c32247c96596df1ab10f0e1e1861301850f0e5ee86132db20f0c185883a8787604c1e183b5083e33ec9598d6907464e3220fc3c308be2f92185c60d100e0eb452f80d909de214438895bf11ba54c4be5865100320e341858649083e1cdc416445f88be12ac30c445f923e24a496588572dbe0df467e42b5856a03cc5da44218c365c2429043c38bba17646a8431189c62162133c021017e0f0c133831101ae5d34210845f195e4e5443f92cb19ae32ecb6f8cd488bf0f042fc8a27151e108c9c6839d1965108e2ee85d91e15108606b974d07823ac4be183bbacfe03cc63b431184ce0c442fc83bb0842327460f8cc50bb6135c2604421878217e456e82fd084610847934423944e32aa210c5d9271a0e6c60f43bb9bc623d4759431188420f042fc802515ba0eec1e085f9144e2a3c18888d311e61b7c2bc8f0a884317e40128add1d625f0c35843bb88be232c48e83210f6215e470143118642306a133cbe70c260094061981317ba099c4248bee84cf233446992cb11e618743d585f5099615e436f8f36831f0e742ee858b19c500361db839d0bf2177436f9653051e019c4b195e1123e2b5403186fd259600343c782fe817f02fc615418d981e192c61a40c395ba073205fc021017e07140c68bd7018609bc61f8b231866136449988311885030e0c68c41164630fc5eb86130186303c022972515825e041338a050b4e30dc121830b0f26452a061cc410bf20e8c4e78c3702c61c2c2ee85f90c32247448f92c5259663143c48311018506360c7826f17ae30fc5918c3d186617cc55a97090bb624cc48e891f18864b149658e1d185a31041dd86f5147206320c7cc3f0842011431497252f02099c2f9818f029e186448f89051882070461b442197ae17e41ddcb23187a303c5018c40831f17742ec8e3e817f00841e18c2f0842009461c8bd7187e30cc2f983bb076e176c30c891f259631040c78563024e58443c4834b017e1bb44d68c0e884330bc56e8bd7187e310461b85f9073a273a1e1c0212db100a62ee80288777151c1338c3e804306ec01040af874619a2010c021015e30ba16fc6451c210b663c282de832303bc0c84021815e00840dd8c46846b16443dc84208093096c024912a83e721e4646974e8323132c39385f50b2e1f7448e8923115223dc4a98a610976365c15992f70eb612e403686b30d72108c2308ab111c60eec4a08a690e0900860dc81bb004104c61f28a8e8043195405786131082064463b813103e617fc5518b29190231d4c6d80ef123a23dc0108c7283e72ca40b284cd0c3a248c43681f32e9a02f442641f3899a187448f92cb1d620d7a0c8c8070c22184c1e18595004a18a40c88c771d6217d43584191a1221844403974d0b4a1b9c06687a508c62282098cb2902620b6463b81650a8e1334077819103e6025c30985a72cba02f414f876f241106460b2854703220dac309965d0d6a02f4042974d0b4e08d45fd42d9826205942f98c7705b2025c75886b18c32247c965835f990631e460a835f19010b660c8836b05b105962c88c808263184c30883d7100e0f0c314813102ca0dac358859505b30b645c58b5f30ce2e6216cc4cd01de0b622cac025075a1624be181630b2a1b9a16cc61d0d6a597448f8085017a4b2cba682d91ae51ac67538d9f30ce39aa32ac1b90ca91aae3bf8c988cd317dc4e74655815e06ec6428b290f4231da2e9c407164116f62fa84c50f2d14e62e998388a5b567c62e4523982a101c63f43638b16330218dc40d08162282133c591187108861ba8cc900561644abc40af837202ba0b7c5f313d104c61eb910906761f943eb8183158e0d8c29640af815e30ac09880af164504c60578c3f18820e742ee8c35099a17d49c789cf076630dc04b8c2c815f02bc59280af026224a442b884918b104c60578c590bba148a057c0af02de011437d85f3076a2ce459d85dd008a219c098416f96de2ce459d83b50bba0dd41f087db0d8a2cf446987890c2223ccc6d86fb004a1694598413186ea158c59e835d163e0d4c3558b26815f02bc31485f3008a0c6c1da853902620bf466d8cdf1966133411080ef13de637c390965d19ae0d741a9974f017a302c0b78c6e815f0ed430980af078617cc13385398bba0e74191d4ed2719099e2f983b5026232cc6138cbf099a14e2098c0972e9a02f466d8cb318de13340778322815f0c6c1d683b5004a183c2f78131100617741ce884910361f6c46588cd11a61bb43c488a311e60f942d28a8f0dbe18742de84bd04ce1b1478680af1bf1099e2f783ad1e4637f4057c80707ae099c43b82cd072e5e0c25280bd032a02ba2d2c50302c65d34000959682630c6c1da81311966309c2d28cbe8a730e6c29c45a5873613342fa85398bb24e3a098c0252122))) (q (ReplayFast.packedGroup 6 0x8bc41d84dd2ee24c9c186831503da4f94181430d87a60e443c182d6848b151c1e989df152a184439d84dd29f25e24162966526ce275c24f82450655038656880e11519094694a8235a3021554939422383760c14170800b06d60eb411180ff020206d41178a9509ba6044c174223860a0b840058a95043f184439d84dd30da53e20d8c739043d03862668ad080fb038418282e1001606442a3861321225d3403e81db0b820572070c2e1001606c408080ff01fa06442a382fd0c26169c18283d3035a0eb42f79091045e06ec18181db083205343f185cf07260dc415c80e101962b1c84682351076088c38687730ce261da11ac4bd0ee2124430e82a53162247c96598d31b3a36d46d996df1b550386170800b03620f4c08080ff2122184c0dd87e307260ae418283ad08320dc40ed81ad045e05342868303036a03f40c8854705fa169c070874d046a08b4186834b107613740f997710fc24c9c3419757062a09441978773093a198c1dd8c89099a2caa1ddc663239a4a3486592610d025332197c54705fa184c2d384bd09221874c58891f12524b2c42b8c7325da3a1473c8e772dbe39c2186d091083208bc1d697b283630b8400581910a8e184c182807d837601f4059d4f9107501f60dd87e3020642442f783ad07a606c40bc8147065e0dc4162807d045e00b40cf81490baa02cc3b9890126be0c321b8c73b10750cbe08190910bde0eb43b482c500fa08bc016819f02924b9a18dccdb19aa649465143058c260bce0dd884084ef07f4282827685af0e4416b81fd05850a56403883684ef5094c5f81fc828f0e440a342478a0617ac29584630635090e9a28082832306e40c8424184da0eacb4b423586d6358a0e0c07f03e5069e13994f683230b8400586fb004a06261e985592122076c08183f482cb0904613412584d2186a01bcbeb03222f52005c165021a02fc010803700160714048836105a60f1c2a38613034e049448e8295031217cc2a38aa30c32636c43384011945069e5f68bef046a2fc2092d2c52b1a5cf459e400b82ca20c400540e584865622005c03702ca043405f8021001502c630c98db277e5c24651400b838a002a026c7351941002e182836105a60e9409291952e9a058c283804d0162545c0f380e50016247448f92c525965cf459b85d3167504961b082d3074a17cc2a382fd052a247448f92c5120a04941e0973d034e2ce459d8ac3166205a40e08041029e5ee2092cbed163a2fbc0058be517c22ad4236403782ca071401080bf021a00dc092891d0a8e17cc123857d0bba53b430c424797da20045f74125a58a4afc13b812517e1048e63697f919b900de01b81c502c900de0b28831006d016e46f8b3a806f008408680bf07760f9402d891d258a09dc01b80bd2e99016e55182f331b60cba01bc3e50a222a8c2f98beb17da2f6c58e8bef17c2138c21085910f7a1bd4c92888f048e048cb2e891f06e2255c45c805b09a623bc54286f3006e11ea1f2c295123a4b1413b8beb17da2c745f78be517c2138c23643bb821a02fc010800b04ee4b1448e830584d20bce2f995bb0c36177466d42958c9a17cc2a382fd0c32177465f42779c3a19dc593400b8be62fac5f68b1d17de138c2c885dd140618745ea891f2e4a5e04482800b17c90626b92883106c20b4c2f583a52e9a058c84893e7019a545c001830529d20a5413b86430b56526c02086cb11c201f43b981890922052429e4165804202fc08681650776151c1fb83e507f200a430980c306ce328c17997c087f3164401443e587ee0eec3098cdb0b220f940618aa287ef0eec2a382fd0052151c17e8cbf0bb20f9627d9652877717cc5f6859117de0ed41fc4165817e00845ee810d0782320c2ee816507750c4662e97f9190905ce1d6817285f3030c69442b58be617642c5938d005218020e8c61318fe3054641991509c6135c2ee8407165231d44c48add11e6251430c413198c25fe4653410d83a20f3c0e8810d038a04c2105c5dd0bf2082a120ccd71e3a32ca105c619123e4b2c2038cae8263074405f80210482008405f88310262082c21185dd30ea0ad2105c20b0bba107a105c5f92fc64b1448e887f2596009402288592ff60f9426f858902c6140ca578ecf041637aa098c0bf106204c411d8b3c856b0f04ac4967e826320c41fb85f92fc64b1448e81312ff509060488045004a18341e58807078217e41d282b50a061b9cba6816308c65e0c24495971ea64cc43d282690b12006404f861d13461a8c48e94d704810ad617c85dd07820c4415a967f154e2e842668a8e86231774188830b933a2cba17cc045078217e418581a9258a247417c8f371e163c7470342f98fba336a17acb5516822d3c0d788ce821b074405f8021021a071405f802105e902be5ea8bef17ca02bc5f842f5906214fc58e410d838a04320c8cbe30c962fba086c091008a2f5430683cb100e011401283a50322140cba681630dce565c23184850a721e943d182690e8a006404f82f505f218744d186990d4a247c086825b259633ac133c40719dd0646c09819104ce350c3bc8b4c84cf0e8c2fa88c91aca273c6a641919ace35a45ab8d47032235420e8c267017e00840e88be70787176c0fa8caa83a3099c0e88c9c84cf00940e8c267078602fc0e886fb078217e43098add14da1184b3f861901e6) (q (ReplayFast.packedGroup 6 0x2bc006804101830b8400582d306c203042ee8cdf21ce1352060c36105a60b8400585f90c32247448f82b72596337c61497bd3189010604880410bba071459d965f1965010604881c500822cf4b2f8cb4815f184c00d800d00fa2fb40578bf11062030a057c07d17aa2fbc1d185dd0bee598c0e8861917b6247c169836125965ef4408400d80fa117c006816f0c32247c96580c102820d7c0578cbd198e063c66d40af88be003400d82e100160a9c03e874d015e05bc30c891f259603040a0835f2ca6039c49488570e76184c0f78173020608bc10d82c4828301f400d82e100160a9c3a68831015d03065f68bef17aa612c5f240af88be02bc6ad81930c32084c48f8805078a4b2caf096e5051e59fc346802b01820e8c03388110cce1bc43308777120625ec4a38731096623940a085510a0256a4663400d88be006c03e82e100160034418853703d217e430c891f12524b2c42b835f03de00a466d41ef8bf207bc1a9990f0ffa18020f4cbed17ba2fbc5f2892117c500362a3845f00fa0b840058613015e17e430c891d123e4b1495f92cb0426263444696fb02d2039c3d9821506be05cc081822f03d2086465e8cdb001a309210cc45f2cc607ba10ac07d015e17e4109845f038a0102109ccdd19be30a44678cc0808317e430c891d257e4b141e2898d111a5bec45781690f660104298965f095e2c9c14e8b3883df31bc63288cf182502be0578bec83d30f3410d8ac683a317742fb8619123e4b2c03e86132de633cc1d195a905f106460c885f31546335c5f78c27190632941cd83b709ae4e3a0bfc4cb196502461e28090826300940988c9c816b0c4463d40b1ae1e31da00dc07d0036009455181910be602c448f89292596215c0d480b503a201347378c270a66306205ac01b154601f40c880b1123e4b2c48e92c5035238740d782d305c2002c1e685f306c2563405a8223194e071437540b580362a8c03e81910162247c965891d258a06a470e81af06c20eb416989090be60094170800b0c26465410a82730a0e0dcc05a85a72f721ecc112822f2c1605a48d8807f25ca05fc64541af98c2304cb088c6e83531d1c5f04191804a2f9c64e8cc5183e171c66440b18be6009405840f9927a248a064c3b7077a317205dc27301f2119406480ba81f703ec14941538be6292a0a6c1c5108102d616983a50431006e3098841038a006a048c3bd18e1006e00d861300fa058cba682e10016073414a883701221bec2f980b510ce5f049df85911406336a05ac2e10016006c309807d039a5d340b1829507da20dc04880cd2122144415380b5045a053410884f904d216ac1529273239a455cac3889310e6054a0a6c02d2d860574432818a816b0b84005801b0c2601f40e6974d02c60a541e483ed106e024428397ef04ee1e9420585ab0a8102462f585030c1a14acacb84630f4a1e8c00c81fd1345006e04882e10016184c03e81cd07da0e94848819100361c2405a401b87aa0b4c4329195041e0a64201827300365ee205ac07d016a062c37d86130b4e064484885ef012207341d282e100160f540a681a904264dccb3b84ad09cd06a603e842b0c2607341d282e100160f5440381a900de00b416a827310520b0a0d4c07d0c2607341f686fb0316169c130825908ee07bc98484e6829b01f405a818b0322184c84881cd07da0e94170800b020606a41088419029906a6309807d05c2002c08180b503161bec2d39091012207341f683a507aa0b141609425072206a40a6807509f209a4128414d805a08bc24f814d0efa5eca0d4c2e100160b1403e8613032207341f68aec816b024430681910c2601f484885ef039a0fb41d282e10016201c0d480b504225b0c9ac84a1033d02d605a8639111612a20d4c0910c1a0644309807d212217bc0e683ed074a0b8400583d5100e040c0d7860d05c2002c1ea8613058a0b04411826507222bb404281a900ea07a20d4c07d005a08bcb1a981b033e05a40ef80bd035102d61d283d5100e0b5ca2c8397003202d44d141af84220ae411784192f724df20d4c2f5035e2b0c13381a885eb09a4438426796421864147891f06de5e320c8c61300fa42440e683a507da0244170800b04ce1c240c8426785a646546b1827305f60fea0c8caff0c2601f40e683ed0322029c36c98b2841719b4b9141a985ea2d5a0c8c07d0322187448e891f258a4b2c13385f9163e082c0d483bd18d635c42038d9a841703b46ba820b1b81099e675826719c10b56215802d26b209cc52b42b9857608441c94289b1620a2439686bd0d81088e1118c28848b1d2c09c4223994e295466f421f887e49fa0fbc5c32bd5069e07e83d3304206040bd83f508de069a0f6c391070e299a0c8d3b5124a2d920bfd8b10b1e2892065c52d190902ce3558cb2812f4f640fb8cdc80fb02cc169830500fa06442a382e10016184c16a81b9075a025c0dd82fd0fc6276406581ad057203849f9861d0696247c49492cb10ae2a8c1f1835e81970eb43f189d904e6032c10f883a816701f418281910a8e0b8400583d30c26088c12282d5037617b4ba681b90fc626dc05980ff036a4f94a0f81ed107613740bf977108d2097cbab8a74848b088c18282e10016184c0dd836b0a0e60c2111c30500fa06442a382e10016184c0dd87e304460b541d681b9048a03fc08081b5035a) (ReplayFast.packedGroup 6 0x8dc1db80b10b2259fc2b180e72c9a18d2068c23705aa0e640688201322d03461cc823705aa0edc0a081e901a2328a0a0c02519920c1c66340d1873208dc16a83b703d202c604b80af0e760b542fc8cdb0162309414e8a54816308dc04b80af07aa0b541db9333053a2a72057c2d5004a02c411b82d5076e00340578c4b073207a465140af85aa003406880af017d034616a823707320edc0f48cdb053a09fa058cc39078609ba057c1411899025e16a800d02c6025c6538c8518b6176c1cc80af08f23362057c2d5194e02bc614870319bd02be16a85f9004a332c0068c5b073201044d78c70812f0b5404b8c750bb602bc0588c7e815f003404b8c4704fa31d416a8c830742034404b82d504fa5fe462e89af02c5025e0068025012e312c64e8a491945025e0068097015e057662a896b18b102be04b823702c60b542fc81a107320afc0c7815d032225ac39a80af12fd063ebfc857d02e725ac635415d87320b542fc94351cfe232c48e96792e120d5c6034097846e058c00682d5004a025c6288c592ff20e74622815d031e263c6084097846e058c01281731992025c16a8025135e27ac63386ed051d05ce0b98162831f048c15b834b031d05ce1cc82a705aa05cc25f8cb313c21e420aec23702c60b544d789eb0afa1bb40ae9754815f5fe4091818f015e202a0b9d7f90bb60f1440285f90326186cb71891d258a048c30f818f0aa20d2c47282b708ba318a0b1c2d505b20b540b9826a81a330540b180d082e70b5416b823705aa05cc14c80250442075a14cc23705aa009461c88050bf2064c14c8c350c365b8c22e891d11864b142a8861e85b3329c621814119690b5e2398c32857f009466282bf04dd0b560dc800d17b200945f38bef030e2fb2169cc7903a2320a15fc90719910aee4838c82857330e46208187187d0ad664182a1830e320214ec7af19450a663e88c328527002c0108bd8844b5e3c11241d58bf20edc0ea428f873a296a128c71111ba094406d953284ff1774233427d804a31ea10cd3cf043109de4f3800884df009464e42678b1212da128c51f09ed038607080088403080400442418e120c5a0b9c3b702e508de551800880170b84005410d85c204320a5c14b05b108be1ea867c819f0afc0674225873a25f2111c5e10d8908661c88782807f00fc2b04215869e0b3c8869370842749ac8ad851b255507d62fc8a0310b218c20c7c5f7031d07be1f9823683d317cc0f441ed82d20d2c7a141e98b2227320e8c9310c99063e1dc847e82e70f141e08e24816b02d4b76416f859e0d3c19441638dfe05764bf812300cd05062ed81f482630f0407984c5154d048e96292bf146e2632020c34d008103ee1ac8399059e21dc13280f90e421d643ad827f04fa1fccb1140f987aa4df416587b3040626f206bc3d10691031e8c392950a9649f2061d59f256a21ea060ccd7184e302c6528cdb0df2135c07c861480fb164403e40b5a58e39ba057c39b19c501f61de81710b9216c41474077899a03b4553404182e216e2014c07715f5006e30887c8801b0034170800b0122006c1e6826d0611006e048800d07560b84005826d00fa184c014801b2b7e031c0128aa31ab60d9c4f586ed015e032405a85872bde0e74409897f13124b1495f88f30c3e18642d496fb008102be0128be717ba620c057401b801a0b84005809104da030400d80d71392175c97786430e7a25a2060c613005220f2057cbf10f0e2f6a048c07d0c260734014c00d05c224fc005401b900e0f54bef83ab020e0eac13680db01760904150867901f600b2006c00d0182003400d802901222a8c01282e1001605bc39d807d0c3202bc48e891f12520b4c41892c52596215c0d480c301a21ff417f861f2ca60d2c3c4816901ce281c7a1875730e20574bd181ed13c503462a18c748187320c7378c268183025c012816f2f8216446518cdb12de32c204bc02501863322048c00d004a01f46ad802905c2002c04897c10182025c2c88bed1946337466d961114aa13644bf80d110cd025e0608029001a009403e82e100162f9c1378ccb012e03444bf40c1812201f4060859102462fb2060c00d1546009403e8be704de331c6658cc9038a0dd405a4091801a009403e8d5b00520b84005861301222a8c30c891d123e4afc96581a90182073404b813101a2329cb088c2881a34afc96283cd27d2065c15d80d08263336cc6e8cde812f32746649611183d0246006802500fa356c5518619123a247c96292cb035206bc0488e1d012e332a061c02502de327460f896f195502be012816f0c32247448f92c5259606a405981af1c3a04c2014c00d004a05bc77c807d05fa186448f92cb015e030c1af80b3026200a41db82b5197d04c60128c9d19920c7c60f40c3801a009417e8140815f00940b78ef905fa186448f92cb0351025e01281310bb61864b72891d012e4afc5388cc680830d8c665400d80fa184c02080c3003620c4020800d0b12058c66d8c2519ba0e8ca768cdb0bba01f45f685eb0a0605cc96580ae82e717e44c8887f123e22bc446861b095e32c20b1c00d0b220f3c03e800d0e8a166c170800b079201042f585890a0662d464a8c170746058c62f82d311220d8426a41638bba0b840058a5112fe02be0b197d080831c24006c613001a01f4061801b1062184c006807d0186))))) (q (q (q (ReplayFast.packedGroup 6 0x34600d80bf0526046406880bc81f70bdc2c040d18bf20ed400d8c5703ae089205ec01b18b102de006801b18aa006c07d80bd012e02dc06840bd8036034408c80fb07aa006c03e88070c260114314826d075e17cc08f9781132a073405e8280823f31640be8c4a8193006c59240b787aa201c2f780c9016d046603e801b188d03ee00d82930016006c05f80fb18aa289c62640fb803601f40058c46819b32dc0c18c6481930f542f780d9075e1474b8083fd04da4bec4d595d30582033cb0040b7875e02dc28e40c19406305205ec3d70c225e042eb970102b6076c08c88a7028d02de13689950501024615d8c74808302f406683db023d008e266841a8037008c2ee8041075e006c04b8a5f029e024446a8097196206e45f6807d0c2602dc61f88fb108102de0988c928123177403e8c812c7226244798c770b7a31ca00dc041075e008c1d085dd05c201f40228629031a17cc0c381d1190232f407c801b19460c6c26c8a130c3617f415c401b8c225c0403e8c810c265e040ad8091187e006c2eb8337023102461da83228047010403e8c8319b60e641ac80911882030404b802317de02dc2eb83fd2f02233416681df05d5008e04b807d0c26008c42040ad875e284a048c04100fa320c0a981b919b60ed499a88d311e618a40f495ba808301f430980910bba03ec04b80d9015a320461280c91962192c66a84ef0082331c30682dd09ba31b43e687d3066204a42728a768193320461f837d11964b140dc8cb1272a0502056c0fb0122177403e8613030e1e540568301066206e45f3814105ba2f6a056c0912c722614459898b12fe1e540c380fb012e03641d0880305c201f43098c1518f602b40dc82dd17ba0da41bd8c5d0192064c167941b04f6231a056c07d015a06e45ee40ad815a30ba07dc09107421774170807d01f203ec6408b39184a5cc465185ef024a30fc65885f5099a2854325938f123e24a466a83790766228c96588570e7631b4069881107c632f41a5863505ca5934bc482852c3e03fc4fb412580fa32040af837c81f70244b1c898b10ae06440489639131223cc03e8b29142a31da07cc07d2db1024604881b9018301f46418cdb06b20f8c46988f300b60a3a048c07d1906336c1cc8c270c262fbc0c983b7016e075446588cd11a2234c07392c5114622c44a988f3024a2cec0a98c411966058c2da80911992183416e8c6f059e212c13280f90e76335c06080fb0c39024605d80912b75058e66d85bd1929054e03e81631905049603e8c83076e193a03ec1c500f9036e1e582070e7e07c2068c00d1822316462a864b189903060bf8cd68123034426580b080fb06ec048883100fa03040b2826d164a316462a8bd9189a03b42ce86ed0dea5cdc62540c1837601f4418800d18b230445928c55143a2f6203ec1bb018218a42f980db046e20c413b861b1246254c436891d258a0944068807d0742061c18d407d8be605944038bef19b601f463782490a76039c60595d1147e047a060c16501b608dc4188277004a1bec2f9861b123e4b2c0d4891d258a38740d7853b04fa094406885ed04d6621c06040db87520b840b288310796201c09280450c525e04071826d02a6265498b829b04d20a0437697032e16081c06d84d100f90496418812504fe0a64271816b0bf200da0b5c5dd322a186c0b58c2485332c843258b2e84ff20c4092816517de2cec66d85f909c609fc147891d258a14ec637937119650a3e30e859b192909fe66d8c270bde0ea417088310402302c36c930e824b335c5f58cd50bba17e4b1c898911e6049213ec165106217cc12880d109c609ac5f78cdb00fa56ec06d891d258a14ec61383a905c209be1008c0b03c20d6c193426b8be6280c0c38c24840f09b41d38aa5262d05960dd816481a3034466b416582ca07140228207057202fa103c165038a011437d85f3001620c413585dd040e09bc32d84e317b216845f6426f90620714103830b1639081e2ee8207166d09ae0b281c5008a1bec4188cd717de2cecb9e84e3258a2474add8cda840f2fac1038858831b09445924165837620c401b818d078205942ee81c504d20394553418d987a063462041e984a213340f4805a84a32cec0c38b38848b02445924221a58a63da100d4072b1e067a06acb7d1e3a2ee2030c0612411027606a809c83d3061c658419186b20f8a05dc1c5008101f65f7807d19b50106006809709de17cc0208c470322316c06c81b918b22f641ce81e901ce075c05f80bb0e76281c09c82c518ae0e1c03989cf06a2297a0f4c5dd001a594c2c88c5683af03cc6264191801a01046238c590bba0dd462b418f84d62f72020c2b50a8e06e454a800d0be6025c1cc80d9031e0ae41ea873b032207440c38cbd17da0edc02080db067e0b1c16180e7041e18d4bfe41918e76025c06c83990be6336c5f7859100fa0d640ea83b701b611fc073845f067e281a0c7c1b902c6061c5f686c71961058e1cc8cdb17de13ec0ea40db98da061c637402381fa0f4c277802304da036c46e82510ba21ce412282c082832f5c5f68a1b17b903460c38cd4816332c40c38cb2815f02bc62d4097838a025a057ccdf030e337204bc00d012e311c15a827c812f003416a802501a2314404b8c4500fa315a04bc097015e03440068c5918960b542fc839d324a315439d802518a2) (ReplayFast.packedGroup 6 0xe841ee8a450b6e03a2008c00b0021006e0058db8801b03fc081400b8016008400680410046006c62c85dd0056311c01288fb182200dc49a40258082003400d8c590bba00ac623837500461d34010810f004a312c37d97310c6d00de2668c4c8057003400d8c590bba010401081bb17b20f1403b8c4c8037008c3a680410042002c015801b006e177402288fb009a133400582a718c627841a6831c809b17dc30d893512520e0460940458082006c01b802b0042043c01286fb0186318426c8228806f006c020802b18de0e641458cda80370084015801b099a00dc0208cb1134a318a00dc0370bba01042fb8021021e186c48f92cb2c72006c3148c810376013a00dc91d257e00dc2ee802b00461d34020802100160a9c00d959f019606ec5ed83c500ee019a01bc021021e320c02d802b03762fbc00583c918de010401b8c27073e4b8c66d403780820efc0118021021e002c31488fb0f8e08dcb71402b8082008401b8045005617741ba81dd099a32c2015c041077217dc010810f184e0c8446588d3258a4afc479960300b6008402087b30bee043c30d861d08be162401586fb196619643fa8bee805701042a3802a808b00dc0208021008a01f40dd804f099a2f8c0058021021e013437d807d0752010401b80450376013c2668cb121ce008426680250bde0104005963912fe26144c392c5257e227445988a52df6065c60d8c0104060222027c5dd0bee186c48f92cb2c723094500804e80fb008403e84cd18ed01f602285dd008217dc30d891f259658e4640404d8042013426680b0809b01140c385dd006e0104010804d184a28040dd804f83ea2fb2026c2a1008b00dc020800d0042043c0058c83184e0ea466d80450df600940dd85ef17de439c13740458042043c02d8cdb008224cc427403780160f3401180410bee0084087826d11f6013c11b80e10c36247448f93e925962fbcb1c8bec80470104010800b054e008c01b809d008a0d340548cd713f60c72022c17318dd00de010810f009a09a466b8037184627ec01080410bee025c022404d806e008c02085f70042138c02685dd1406304c74e87231835013602080210bee00dc02281bb009900de0118041001a0084087862900fa138c01b8c59188a17741df865280fb008408786290046010463f8c6b2ff201f201bc021021e18a402085f70016006c271803701c602b42ee83a1265a186c376891d262e4afc06540ad8042043c314801b190615f442740378bee08dc30d891d257e567c637890718c1008e0208023006e0272054c04107324ae44b58cb2813b00340ae40378042043c1348023008200dc1148cd6806f0e6402092b9045232ca011c021021e09a401080410bee008c022803719ae27ec61180978bba07d403e4037804201042fb8023008a06ec01b810b1836280c659404d8b7e2fba022cc83018231fa011c04d001a0084087800b008a02440118c4681230f341d7826d10125e040719317040e0a6c33c821d0006014c09681ff0c7e2654a518365296e591a011c04d2f02038c010810f0c52002c1e680410bee184c0118c8318fe0734b80815b0742138c0ed932d02061bb40bc98512c39013602085f7001a0084087823704ee186c48f92cb009a077404e404d846e01042fb8021021e09dc30d891f2596024402680970a46320a04bc091046e01042fb8021021e09dc30d891f259602a411b85f7021e09dc30d891f2596042c05940918042043c13b8237008200340058091188e5b9c04b4091801609b411b80410bee008408782770c3624741e6809127d206ec5f58bef120e2f82048c09118fd02a60dd81a8813b316462a8a7f1895025e0dd8bd880fb06ec5f540418042006c0068cdf013a26244798a151969008e00682d3188d008601181c50041008e00d8b3d1672091459d85f72c7217741ba897f13122ca40dd92c5257e23cc58e888d115e186c2578b2e8017002c0dd802180362a52005c023001600845f785dd038a2f741ba8bec80430104005c0230016008403e89c1017e07143c88c2e80fb002c62040218042002e04b807d00462064005801b038a0abcb7f80a8812f008c03e800b0036316c0e28c85060e3372011c02317ae008c04b822b0046010204bcb1d0047008c5918097078a31042ee80771869025e011802080cf0e8440285f90326247448f92bf0246074c965881f103a019c40887c30f7e1b743cd88c48047025c08680230cee21fc965809d103202a600d8cb1189a58e420f409d8036337c62d963919b9025e006818d0cee22144cb809731ba315c04b88190161025e006801b015d01f600d841e8083006c5f840238476006c59e40219886006e00680b700360344308802109ba1cec011809709de02ec07e880f29f24d0c628809d034d008e05b801b01a2008402086fb0a6e046405e8b25004617d46264023873a177462680231889010600d8c57023202f42ee807d31b624a442b8a9b017a1774c6d892910ae04640648577015a247c96581270dda0bfc3c4892310da17cc1ce89cf01a2184405b801b00421cecb9a838907ae31346278bf7099a17acb26820f2f121b3c07f82c3015203c4020977a815b02f408c801b01a2008405b802518962c94b9880ad1821034600d8bd901f202dc05d80d1023202f41db85f9003601f462b8c510a6e0dec2b1859b1891)) (q (ReplayFast.packedGroup 6 0x6d624286e6835b1dcc59b8181a7c60604140418983ee57e4252858108c624e20c0d3e30ea61d54911404da3ba013484a417b8c8207ac5aa413facc24d52080c6d900b7016c09440fb84aa1b62044c003121e5594041c4810dcd01f60c581d522dd01de20e8128806f0714070402b879a0b0c162827328ee08ea00cc0fb10be5a0a006c129037a00340dd81b903ea0da2006c00d037a06ec0f7400d837200ac00c800d0202029c050804b006e4d841214037a3b6477421991d8805700640068101006e01f414981ad020206e41e99361268a2a64152842d050e020c8e086450c721a9c1c883870c5a0a743d489f5005601da03ec26b26c218b41324037801a00640dc80e1002200dc149810107a656149b09345054a10b414387732382098435382df072a121c24c80fd0aca01f200cc0190ee213ac09881b9001a06d400d883109ba1ecc070812d002242548f0845902ca0af40af401989d6006400dc1bb107500660dc800d020206d43b884dd2b3202840258088801b00340dc8019038620c437d82a500361f7c06085ab0e8604b200cc1b9003206f40f44019837200640de80e0803300641b481bd0021006600682a503720f4c00c860b09d606dc3428292803306e400682a50032277c3f1883b0c221ceca7c8a0709ba0b14bc48169070e09d4bb8896704a217bc12f8485033d0066053836b052613ac1339094801b0f4cc10817b030205a430781b9027e06240de81bb0bde00341f880e103de00b4128883b0ee21dbc50384dd2e6a0e1c00c819f081e5254526426b84d6593c854843f24510946149952b23ba43b40898250831306240dd836885431dac251429daa42631a149d1dd212a10fc8ed421f843e04a2144c02102b509e61448128839723ec004415787d20faa094c15718e604a40e1812917be09e40e58b2b0252173441a8c9084f320cc64b41cb839604a20abc129037a055c64a8bdf0d8e32220abcc31053a055c153827882af055c5ef427982ae0a4c13c8cf485270a740ab8129054220bc5ef8c91192a0edc087839d0f020f8446588cd258a22c4b768eb90bae0ebc09483d50c1209b4bc080e3055e3d4c3288293158a027437d42af829e0b3464992db055e1e5472a42af85de3952149ce1d052509e60948df30b1a09e446542a1992e055c5ef829d05420a9e05a8c888543305c64a839d025206f414e82a1192200245ef88fb0c0a1cac618429d853a2caa150c29d16560a840ab8d3102163b3a150c39d2572322214ec1c702510a6630283c5258a4afc4c6881d31ba05a43d989f50df50a4e62f800125c10a3e1c2838332190a2e275800884fb1aa4ad84279a58a071c5b696ed1bd5092620a99270825055e0de81288187030c0ab41a789de0022092c2790dee3af2074c0eb0b7502f641182c4808b011407680e9017a07840924135837207d2077c249034e03bc05f412f84da04bc09a8763012e0b02128d117035a458a05cc0b9072d092607580ed019508ee1c897e8843f08ec124821f04a2430a015c02b04fa374a143d35326a90a160af811906b604b2140d21d0ea2487a13fc12d02be050414381ae84fb00ac6e2879d1b1d06ae0d595fe84f70f3417642778d22532a137c6cd0b9509ae9159231087242b2134c3af1e05099e046811884cb0994915922d08a648ba132c265247611249224265889a111c91e4251849210f486a42498476087c229843b2189087e22b8455043d091600c95b48477136cc298459088649d211bc8e7247108ae1e8850e845315242a5918e844b03ccade84fe843b071c0a04217921a1572103c5030a16059a0ffd54d29f210c403f94df2e9d07d600880e083e318e4beb40f9832e03040a992d7035d030e9f780f90986030a0f7c1e900120594096813106b2057c0dc8add03a205f41db822283d3059409680e106b2077e008815e82af055c38d920c83bb5a0c430947a83b714640aa400b80165ed20ebc00b13a100be005802e83ab002c8a141578016055a0e9c00b2efd07460058be8835f002c61041a98016375a0d3c00b1a0d065e0058c3a8323002c7a7418d80163bba0c3c00b1e01060e005859e82ff002c748417d801632e20bcc00b1c7905ce0058d3682df002c689416b8016357a0b2c00b18f9058e0058dd882bf002c629415d8016330a0adc00b18d1054e0058cd28283002c666413180163342096c00b199d04a60058c8e824f002c7074125801637ea091c00b1bed047e0058e0c8233002c602411780163632086c00b1aed040e0058ce881ff002c6e740fd8016373207dc00b09d103e60058f1881eb002c78440e9801636ea070c00b166903460058e308197002c71b40c980163922061c00b1dfd03060058cac817f002c6a040bd8016397a05dc00b1e3502de0058f5081676054aac40b18e1e5912057c26d2bce4bea056c57f29ca1602054c7d701f502763e9980a8013002c00440978706548a044d1e123b210dc8ed407d80fa085c956924d0fe24aba03ec789124e4ab495387f7249d01de03b807d21ba114c869407d88b2115494d4077a1b24a9422b929280cf1244ab7405b894e099c02d82c9089649a202dc4573141013e84a91dd022e43b2026c115222d0116005830e808310b407a4037a12a476422591dc805700ac6e387951b1500ae3c987991b2100961cc81ee804703b40b740218766) (q (ReplayFast.packedGroup 6 0x30e2031c063057e0ae4a9f91fa80c7426414e806280cb48143f49206805f1a74017946729c6019415f81292a7e47b2032d09704c2018ea9f909a805f1a7400c822d04ae0934017908b00c6425c13080430cd6426caa6906f0ee21b4431d866d0cde428485287e9214e019404990a280cb073c34880650dba224c44d878d2a39018ea4f874d00c6426c05b9471214255348378069026712bc3488065055a253205bc0630d3a10b4834909b20de209405580f700d30bd48514063a93e549caa688db0eda41a483790a32142078c9618064805f093415f8129005e46e402b91bc805f08b409482bf0d3a006403191ed2a9a1dc488c86d12ab218ec33691f70fd247e403490ef005e024e41196ce80d31a743b8955923ee1fa48fc82d3057a01a40048241196e12142b8862080d315d40048001036a6382031c019006a1a740e7949f0ce20bd43a687710ed6483c90686910dba19940318051082a11acaa6911d00ca224c4a0936b12f61c040f287750f160b843d4921080c70064879802f085a4472017c03110ba216c9b5874903c60194911401980324684017908304ea0afc15c81292346467c8ce919b00af1a7401cc7711bb500be00c91a10072467415a91a3053a467c3b88019234200e48ce802f053a14d48cf402f8032468401c919d056a468c140919b2a16099414e919f0902024c276803d005e1bea01ec6070dcd00be00c91a100724674140919b00960a748cf802f041900e601c807500324684a7e93612b32538c8d1863905b200f48cd89f50b0900e6a718039233e53848d380750032468431c869d23460b648cd804b2d2610548d2874f028213bc050403d8072467c00c91a105b20c5a01cc019234209aca8f91a2805f151c00c82e523410066017801900720974aef91a3210609cc8cf862b023100e600c91a3005e420c15d9345233900be01c919905ce00bc8c8824b2a9100be17380192346024c18a802f22ba01c42b6856f0ad204cc8ce91ab050e466ca14804b2d2646a49d091a5053e1f9c01e85a3091a047c0c386ff032100f62d684ed00ad00be1739431005e466ca1491a905ce0c542a380930b4600f48d58567091a04dc27a403d8032468c34583250fce1ddc3e5896d113655241168026805f01a418a801923461a2c173803923320a1c32e919d29ba01d4a7091ab0266469c19290e9007a50c428885a304ce05fc017833b08d602dc20480bb11b21cbc0314267807a197411482670282009c3b78893234a4c8c23a8408805f05fc0c3833b08ea46943b7802f06ca20fa18bc9bf23350c56aa282e78072466400c91a3233e0b0c153919b233a50a402585c529ba01d48d480a5232246ac3f38777045a53f400c91a30d16151c2b6915d0197009c1929490807300648d1834b019600e48cf40cb81960d2c00c91a3062a466c143919d268a0b9a18ac00901960d2c00c804b2d2612448d2829f035e0b9c03980a109de04c437b814085cf191c12d8118841b64148ae40cb86960c5400c91a300730b0c153919b233a012c03a80a5268a096a00cc019233a083484180cb05ce467c13b919b04ca012c2d1894b00710b9e31580cb841a420c06587710a69032e00c919d233e09dc8cd80cb041a420c00c919d233e09dc8cd9429235252948a6919906260b9c0af40cb841a420ca419191009600648ce825728ca029434c806f234e0b148878895055a032a106c317041a467c00c919d0526466ca938009091e0a7c0d791a502621bdc3b88140862f0c54106c019055e4672031c74904190066a8f90830032467c164806328ce466a09cc013082d0066315801880c708b4a3c915d2a3e04e41269191281246ac013889728160c9434a90830592018c8cd910f294a11dc4ae914c862b18ac8cf4139a68a096200cd51f2a9a443c18a919f28f24574841813905920454235919b294a527ca33914d0e9a1d941168019095e469a09cc0e7233e420c164811523360384a8480510271018ea3c915d00c608b4a64889910c6095c841811505925a0c8cd94a522990c563b8869d0db221049a294e307da096214cc299119508de34482372466155492542378a9608da06bc3d101ae0d0c125836c86234bd4c1f430f8f722082186c1e1035d0c2e0468118861307d40af430784c2435a182c2cd060708a43ae42ff857a057217ec0f50d8e05e217cc22925190bd633894aa812f0e34749809685df0bbc17a926705024a4a17ac29d04ee49b2177d28524be098493d42eda3e247fc140921485d747bc15a91ea85cb152ca868347233904a6227812885bb114409442d9889a04a2046c08d02510b5e264812885ab131c09442d38b3204a2166c4e102510b2622581288587112409442bf88aa04a215ec59302510aee22281288573110c09442b5888204a2157c43f02510a9e21e8128853b10ec0944293887204a2143c43702510a0621a812884ef10cc094427588b204a2139c457025109ae229812884cf1afc09442298d7204a2048c7eb012107ae11481ea844b180c11240a98c1a02a20a3c38b028d0196032827684cb19c49d8409d8c1a0272067c3d5019d051e4e3814684c3111c094425fa85e140c5724255ab9a2122128c4e70a9615248b84229845246242aa92a68487459c273854d240d08ee13683a707920e5a0f5d17f24fe153494541e98dd217520e1c62f043d) (ReplayFast.packedGroup 6 0xaf42ef87fb0b62155a041c12d00520384008815f0f2a057406085ab05ae01dc15e929324e60b7c214407d825a0594008815f0f2a07bc00487110e0e1c3449d81af03b20a22014c1bd0261008e0e4800d824e008c00680290376075409881af023e1bdc0ad815d00fa29640f8812d0fc21a1a006c12702b6008c0ae80c11062054c006819701f224dc04880e0801b056c0ae8009001a020a097c12f02f9049e09381c503e9049e0118131024e03cc09981c5032e03040d780e1125a20c40a04133824e03cc4188127025a03cc0af80c1004606bc098815d0bf6047c13f8961037604644bf81d106ca4b14117412782ba049c096412f82be06bc004822d03c2151400c4127825e6374093412f8182265c44281bb038a074432c80e0804704c40e28022812306fc0e8402382ba008c0a980c1037603840e880ed0ebe04b2011c3a702ba0304004812d1062047c0e280e103ea057c011879503760744076809101c6065c0848727224e449416f8262804704b40ad80e102be008c093c1bb03a1020ebfc81d08053072406081c50376047c07084cf02d2074409681310052065c27f8727044a21fc2d992cb122e0c22014c11f024e05a40e880e101da06ac0798aab028e175c5558147026203840e880ed03160f1c08f8009035e1bdc4a891230e4229bc24984b1058e00ac01482c50e2e0e1c04193f7065a3b22093c1d101c203b455584cf2239047e08f81c90281047e093811f17d5049e66b821d18fe0edc1ce8b3730de0884465411f837a0502079c1530c66031e0a981c719be03146428b3d073a0aacc3740c58392054a05bd09d052647ba052c2b90502425a049c2ed05d60a1c16c91fc811f0b3416a8b2e810704640af8009035e0bc40f0801880df048c08f8163024e06a42f18a1a80d71da4ba7402b86ca083c01540658292293a02fd7810011016606382350a9a15248be405781c6002201cc49d00710146882906b04ea441a01cc76b00b500d601a8039227a0a7489c403984d60ad489a4035a27644dc1539144805f00e4c70854700720144032869d005e00649aa95570026015c9ed8035212e41ec021805920ea145c09e81510305016634e8fef006a1a749aa801327b6425c3358043268a422caab907b21423d9c00e81cf0c7619bc852851500b2017c03590a7033a51b2035c515064a1a543bb867512ca4c8c4ad897b2962102202cd0a10a4a41a41418e04806b1a749aa801327b64d14aab85472a9a04a48f99001223246e401a823100b218ec03590ef03c62224018406b8d3a4d5400e805f28da1254004405f890a11a202cd1b922324c243b382c523ea0ab461f4035806a47cc8b291b923f2199411883250d2a009c449889726d624540f286750f960b848fb87750cde1eb202bc0390d3a4d5402c93452aae0144aa68065005e01ac09480572b2a27d4037952722ca44648dc805f23f101be4fa85110a8e0a7c03781af003200d4141982b2386489c8b781110462023c5c4802680df244487590fb00de439202bc02f00720194028806b0d3a15d402b81292002020c004406b8d3a4d14aab954d1ece4284049857500d6020c052910903fe06dc8f283e7091620ea052d54d20de3d9c34e9355003a4d14052946d0bca02ec0b5818709ea064407986ff019213cc097811e814b422c837938508d2428c162863b055a05ec98484f10191020e28198ed0dce5074337877b08c609bc984406b810601aa049d08b20f641bcaca90a713ea017e192809280a3019401c806300a20afc02f90a0812702ec0b5817f01e609ec064405f8ce21a7436886d705ea1d34116824d2146422c099842d20dd014601c98e10032019490686652136018c33880390d3a00bc1a581cf00a21c7414f90f305ea1b4436b811f241e20d4417822d049a1b7470a8de71c2e078c8de839d0772221c02f8691052e0f743a4884305a2232c10487c106ed01462a380630ce20cf4028849b2ab6105c20a8a21237a1444244955728da45a4909806f8306009c44d891280cb00e434e945c80c7018c15f8261212d018e84d812923d900e6034803905720a0484b867100c600e415c80690502425ca93802f0032428414f82b90502425ca939069050619c446d90a30d1e01949848e130da21b64853869f045a152484581e300da221c3a493a7306e0822032c8db2146047c33884eb09e210546fe8015002612d40de810520dd00e60349099025247ac338802f0072018e3b686d10c865b1201cc12923d6549c14f86a10c5e047a017c019039e00bc031822d04ae0934034803900de0ae4094920700ca46ec8f5866f0d2a549c46d90f124061dc4aac86432d8a4804350866503c61b7414b88870f6e210a037c06905a6422c84c90a713721fa484b90a50ce2549c46d87712ab241a4851864300de5b14850406f8d2e01b40e7866503c61b744438749018a1edca64403980d21a6c0379099050200e484b406f8d360ae4094803923d501a6034909b057247ea034c29d057e4262031c6d900c6029c00484ef00d2541ca81866d31dd01a603180a70db200242778069240e0a74909406980c6029c36c800909de0af43f48069053a0a0490891ed05ea50740259483014a10bc03781b10b06066461c4069814e0024277920523f6507433782610daa1a7c8f592032376012c052842f00de06c42c1911b055a)))) (q (q (ReplayFast.packedGroup 6 0x1a600680e1034e01240a98023001e139404f80b101065844037404d81b255aa024c3d901150116034909d055e47f2015d09b241209d403498e12415006617f812c802348541539208801b003400781d0801b04b4098801102be0e8406080ed001a060c0b2400d801a20c4006872502a604c4004801102be00640ad80c10cb2206443f8197259623ec03580d3025d0066096986901da0302006c13101820bcc0e88141001a042c0a9400d83be0e8440180c105e6074407681930282133c420800d025a1e5400c81af12a22584015872112fe26144c3833b116621b40ad961b023a0b3c1de8340803304b4022815b05e6074400c8840808b0bcc00481df0f2a0e840e880c1042a053cbc04019801a20dc1f6814100560cec3908019032e03ac024857b04060acc4568855008901261e080eb028205a40d1888310da011616681208033043c41b833b052a0fb400883a903760bec0ab833503fa006419c8185138e1704bcf93590cf2013402282850086012412d93fb30ee030a026c10f2a810116087888b009d00663eb8011021e15ec102964704360a1400c811901460132015c1c9001a01140e4810f0376074401580c105ae2be2022c04503920c2a022c1c9037601e42f6822d021e0fa41f68109008a20dc306834500da2b7c9ac404583a220c4035804480f307240088085021e06ec00480db0bde0ea40dd9781033e037c9bf807907da01f206dcf4d14e60412015c02b09f101ee03d935880fb590c56f404582620f2400881d102b6057c07997290259006608781bb0032040c022883700fa0a141f698ff01c6036c074819680fb050407f80fd022e1e54086828500f9006600c814d07da04c40af812d00121a4cab99780829b54fcaa4823c80330a140a683a900320fb4100963f0bda075a09ac27504d6426a07cd09f24160afc90a40f5857e0a7413090b481df1b64063c043261103161d98a28811b0a649ee406d9476010c36c4045839200ae015839100da0112015c02b00db03d41e280c68057069c27a96b100da068409a80f50fde038425e802a80db04d40d380e101ea0c2c06290e701f1011609a81a701c203d4022808d018203140358819032d011609a81a701ea1fbc07081a1097a058c015c0450ed200ac077404583ea1fbc07080a7034241f403680450031058e1ca81a701ea1fbc07081a1097a08ec077c0ef20f904d607a81a701c20304062815b26e222144cb95a5025903d614581a7034220c40e6401b84da2a64160400f801e006a04ad52b012902ee03b927e804703d405d802281eb04c400781ef02ca05f4096852703a102ee05d81308193002c29b81d2817720c40f78163030e003c00580c9073a06ac09a96a9017503260bc980f019102ee07a980f017506ae007883102c6061c005839d03de0f7c46692cb1022178417e8be4830f20c40b24163906205944188537001e05f40e981ef301e04b209acbe50f2605aa068c0d1008652aa05cc0b903d102660de81350372026208cd0ed23ba044c88b4099837a00240b18099259200640a6811882c706f400481bb02ca04c400780f3107a23ec0cb827d01810536186815e813306f407080a70616053404c406daa4245840fd81f9145e01b20a6c009037a06ec0b2811902be04c4060800f06ae03cc1dc816313e2065c0be88fb0a8a06bc0f09082813306f427c408f84a2090a036d09721320a1c84f406386261944ae74043811e19c40a68043049e4d140c34043829a018c36786390086538c25440438ce6023c8cf80630ce219bc116806d11264dac02191ec80db018c0478671045a47748f691bd23f60a04036892f28a2482404c91690632484c2b79770830f061c8f6404380864774aa99210835306ac0d441b191fe4e820d5c1ab217e0a0486441ab857204a492f41a9a4da4a1414990d881971a54065419d80da10920c6c18d24c242dc15c9254831b0634094829324e5063686082812195018e12b808f0ce619c4337822d003205348f6921100c64824802818728f245a40ce91510c4e06343388257029a018c0479209045a19cc00c91ed0cde48440c3947922d206741059150833b146c1bf414d8d9e18bc0a684f8816f02dc8fe4191a8da56d20c6c6710c7618e4031920921360a4c8fd98e126aa64a42b24187a1360a4c8fd408f8d9e047c25e86710cda023cc81800883070d64b3c8301119616bcb9d417f88fa14a4092c639024a00749aa417b80b6128c99286e12d1505ce317805a82c70e7445f415da1ae0abc9404151ab6a539c84792fe8293539cada882c828f2e240184137826e49ac13a926e826f0b7409492a0817302e42ea413385920afc9354127a51e4a5c15a9276824b18ec2058468824745b48b4826b22d503463b286d88123018c8f7920905924272041c18d024605cc68180d080fb0fb4092406b818e439c08c4029838221d40f94025857a08a490a4021859a2cba007c2f3037220c4004808303ea057c0968091001e056c1a788070c221b9c232824700521e54070816500fa00942518057004206ba012c34f100e18443738465048e01ac3d980250b121fec1c08978804b140c998814f004902460fa817d010604b4014815f074220c40f781652dbe262c42b8981032e14dc43d815a81070384060812d0052008c0ae81ef02ca00440af80830f2a17ec03587b300ee) (q (ReplayFast.packedGroup 6 0x8c9aa8013015d01760348481032100ee01890d704d6433c00c8f750d5e1ddc01d806909024d14849803f0a8e028c04485d5046615cc02e907e807f1bec847854d20fd00ee01890d70fe63dd4357890f211228c42889345046600fc83b8a330146008a018c031012e28c401880972aca422432f856d20fe15ac913855f0146151c7ba86af28de41b49a2803b212608cc013889326d60794170805d21c2512c09f405d8fce032a018d32b2126018407090cf0a5e4384238907326c65024a73907f244e437c19287e7055a12bc74081511c75001600280de804705fc9c3400584e609d43578005251e008c99582392656474c84795b5146611c48c592270922451c01381472215008e13a8273000a4a3c82780a3011246cc11f80230116140c2ea8481024a0b8a011ca31268a474c033910b0146151c827806909021754a368573244e462c1928027112e2264a05886328f600c48ad914700aa008c216400584e601840748547012e15ac2b69565244e46148cf98d7268a017432f823f239e0c940138893112e4daca0581e528f605d4170915902760012074c0612656473c070852f253e11c49b1940929ce44fc8c29227253a0ab419287e7187e054463640e1a6ae10a431c813881bf09cc357813700c24992022c1f129c500ae022802a81971ddc065401ba68a006a06ec6430c725d3c115933c81a7028c0458290811b034c04640db831a03d40c680db217209dc86140db831a0abc164925681b3474495182ad2289035e9f687530ea24a82069c0d704d6034a06bc0d7053a098492c40d7a4c60a0493a40d3811a0ad416c9254819f0b5416b8b36819301a497c40c38146004407782708163140c05840c1a27a09d483840bf802203bc38f40878146021a05cc0b9017e4a4415a9278817f09ac153928281734a8c944829d25310236046926124ae0a9c934408d811a49cc143928c811b09dc161927e8017023400540b782f6002a058c8eb001500f601e800a815f092400540a98a9e002a052c48b0015028e303800a812f168c005408b8bca002a042c82f0015020e304800a80fb06f40054079906a002a037c4eb001501ae2f4800a80d3179c00540658c5e002a02fd3ab19b5015e312800a80a71a6400840418d3a0102021c87d0015008e31c84168033071c005400380be000c1d7826d032a0a6c02980228007072c00688390016000c10781c7075e06f440383d5020e052c19980192ce2010c10c8065266618b402b406580161824403819a8087002c304880703364df200cc00b00320ebc08383d50c12201c0018211041e09b44ca962f14d602bc9be401980160ebc08386090006083c06797812c5e4df2001c00b001a0ebc13685e90032011c00488fb01c65e0441c88070c120f540839733000626540a581452aee2a4c02183ef02cd000e005800911f6011c0018019075e201c30481072e66052cabb80430201015e00586070bd21ab403d85d48007000c023c62d0015000e00581c700320ebc13681bd00060c4402b8096800709b400197370011000e0058047038e000c37d801900ca53f4a5b808e808f002c54981c711160b12001c00b003201940e383af04da06f42f4860700be011c103857f0b0201d4b17811b05364bec00194b70baa4d6416240658016071c1d7826d037a062c0328a4f0c0e050c2159671058a0b041c7819a80c318ac00540198032017a026c1730015012600580e3158a18bc2724043801617a42418622803309b41e683af1012003400c8009280623ec36d81fd10710066005826d079a0ebc404800d038e06f41b68043002a004c06e805300320a8c0048713020a0b2c2028838808700241d780e3004500de005862d0039008e13695d525f500760e1800a80334c2c0b6870f25f500360e4800b8016003442040118db2010c368400f816e003c05291ea801f02dc05281292131002e005800d801a00da005c1650262002400e800d01c2069c1ec804902a6008c06c8add0016144c026400b87b201240a9801d0016004400680e1034e036439d839d03de003c26e85f12bf216e43b585ab00320a9405f821f02560182008c00d01c2069c0118add01b21cec007816903aa144c0b0833f14be2974147400b803a0e7400680e1034e0f640248153004607bc007800b07be2334965800901b22b740268513002205a403495f90dda16ac00c93a924361dac90a87e7025901a600680e1034e008c28983d1105a1cdc3b0876509ca0b6c2d5814901ae087a008c00d01c2069c1ec804902a6008c00e81ef01b22b74026851307a201ac41687370eca01a4c5c85ab003200448fe406b873a003c2f895f90b721bb40b592dd02dd01a606c81a70a261cdc3b0876509ca640c091852f2a2101360f7800f03aa062c1b49162803b0f640f7839d0092054c00780c907be232c45a92c50c1a00340708023003a0744004815b0182180cb549739032e039c39d86c3059e2b740af401d87b201240a981ef073a003c06483df119a4b2c46588a9001a03840d380230a061834401880707a20cec29b87d70bda1c8439987370ec21754026974d032e01ac272806908d21b941b6801d222e3ff4158822710ee0aa48db406b801a038419d860d100e140c2f685d5009a1c841e8800f0a120b6c3c48e7d0bc601ac05c83af010501ae2f6850332065354206852f0151) (ReplayFast.packedGroup 6 0x627c24b80da8047015c0038087008e00d4011825f31c2002c0368383071a00a412b825305365ba424b849d01b500a60038057010e008c01a80532e9e020c023825f31c20064599804700c20f64505818b046d008e02b801900c20f640238087006a012404d801d268a11c4014814929ce0f441ea8023258a232c50583e28047001c00c8b33008e2cdc011806730d5026e00380191666011c59b94fd00ca02ac20693a100b207ac0678229176d012602b80a9285e1ffc9aa94df01ba5e0201ac087006a1dec04d87d30091026e01a80992b6a02acb9293f48133001c077403580ca001c043804701de209c41189c30132103420582450032087c44591132666039401a409980ae02940a4808c8123018400c8b3116762ce40628b268117006459d4089800e00640678302810f001c00c807d166e01840798b1d165e2c2c4cc88570b1a2cea042c019291d01e60038019166e2d345ab8b430e4e033c12a4063800e015c114806d057a052405d406180320034594404f800e006402b8807045201b40a48077019e02ac2469274804700640114043800e006459b8b2116aa2dec78e8bb68073031c01c404183ce018a00ac0151a8500e600a8cae803f01ac134400b803e1b62003c0190016003403e808501e6001c58e8b3116722ca459d83c5301e0e74ad4834b141625fcb7f82b71645001e04280f300120034005807d0072001c5ee8bef07720c844248bd511f62f5a003c00b001a02140798039078a021c43f8885132e22bc390800725960102003c00900fa007c0308a0511f617fca608007011501060208c8119063054c258c7880830c846138c252dbe307201cc00d00fa232c46692c52596021c5ee8be517de5b7c5f6400b8032015c004800d00d60184020809700ba140c0428043146a03cc205840d0072122405c974d06f60da40278019001a01f458e8b391652002c592404180320054006807d0062028c03c82d7163a2ca459d839d0136006459c82bd003e5fe4187875f008224ac5938b2301ce07b203cc019014600c400a8009001a01f40308047010a03cc03c9273057a320459c8bed01b202d447d8c2480f3006400f806131c211c421494fd13be0394060913a80870184058805b032a0a8201cc06100721c4424380b68083085cb02401f80f2002400c80a7008e034c00f806101121dac3b280410122036c34d804281130184040401f81a623ec04c80e9003e1914057806101a6022402382a5043d03a6074801517a62fec05a8bf281d3006458f40df81e24d5416f94ae81a7026406b8079010a0054079818f01a603641ae8e9b17de09f45eb40d997da206461f40d780320392069c0f317a620645fa40cbabee07c4b6340c799661bdc60d403b8032294a017c01904b200bc01d40b980d2535425282f703121f64b2a40af845a007c31e86d6815b00640d886fb011e02ac00c80c7014d02ae03280470119028e00c86fb00ee005204fd4512886067204dc08501e5022e087810915e5007e04d822d0db2007c04580368137011c045801f045a018406d821f01221a6c3b5802b008702a4021989f03ed0246030821f28ca036a041c0833091022e11680898032029a013c0572aed007e023822d0032029c00f804d045a54fc00f951f008e024200fc22d28ce08b4044801f091e011c040401f803e01943b98181023d007e9a2822d0112007c33f95de803f537c009801f29ce028c9a2822d011227fc20b80270dcd020604080f8811301d4a5440878cb20052040c135213a09cc904406f8d3a0042033c229057a036200accb100ce01e4042807d003200c400a8c77195232cc04d8cb4802b1bec5978c7717c632cc65a97f90016269c1ce8c63189a30d400a88911801019e02b8047010a019c037807d0032140c0048be3196a0edcb86800b119631341909725183501be0338085195232cc65a85e10f266222033c07918ed0186037800880bb025c069402d818600b201dc29f007500fe15e98e2807b028c056403ba1ea2c82010c0cf0042047a019c12701721d3c06b92750a96460a018c0190df500b604b804c804f118c232809f084e00b2011c15916a900561ae892a800b00140328023055e0ae4023928e800b0014032802324ee0afc00a4023800a019486390cf053a0056023815c800b00140328047002a433c094928e802b0ffc0998306800b001490e8027268a00240028023002a1a74c709361085a004c9ed8097007a0064240848928ce52841168041104a00cc01891d280670afc0cc8b228063451c954928f3276442a013d3450012001400a926f2396555c8bd803122aa00cc09e803b0cae19bc3399271235e0ba4118815503ca076c109888728121d24013922680771a7421691332aae45ecc708547268a472c00886d700de08b49328133022a50240ee8325244d00c6002926f0d3a0024018806f002100c6b9180088047415c81686710679005600290bd21b619c434e80152d8e105200ac69d0ce23dd4c709361268a10b4009909320e6105c01e84810912433c83681132942519c05590df045a03da002c6af000a42f47ba80310032435c13590cf00464384a7f9077002a01a4240805d268a489c849803f0a8e028c04485d5046615cc521907e802b19ec2088415002a004c5198081010d008e01890d704d6433c7ba803b244e15d402e86a72b6a))) (q (ReplayFast.packedGroup 5 0x15c51a4019803201ea003c019000e0082024c00700dd011600c805c8087001c06140418032001c0674011800e004201ec305000900ee003805700d900d6166800480672ae4002402f80ae51ba016c10b000900ae00c81b2805303b40024025800e1d02011c1110009007e02b85d4803b001c08f4013801a3202007c7230f76027a002c009008e021c00280130036007402698e1001d006e00c80070a0601740164013800e006459b80610026021c5908b6f00fa006c1d883d507c2010c468822912a601e406a86f701122cba00dc0570032001c023800500ca021c0098b3700fa102c206806d002e2ccc0a4821f2742026c050888b104601cc00d87170dc60b2c01280428037001c00c80210065005e00c80570816201c28186e700ba0324a378463043e5d3412287ff01bd00160038019003e004c00b8b21008e006c05f8b37004609e410f848f000a1bdc04540238032001c011801f00262c8459b808b0dee032c0024023800e007c00b8047003602fc026401f8032001c00b801b0026011c00f8075145a271401e80452fed007e00380190036005c00f8047017e024c30b804b082e523403281ac803f006400b80a7008e021c00d809d29c6160c014804b0142222c10880bc802f006c00b801f0032011c043801d009653f459980a1010e011cb788823011d007e00c8007008e021c00b801d0096105c30b826516662cdca4680853011007602b800729fa02ac036800707ae02b200bc087008e005c00e80e1009900760238087003a005ec7080168037021c023801b211e007c0118017805e003c02b880700d219c400b9563005500be00386450021008e00d908f006e007e003801b211e007c0118019148d007e00c801b211e007c52380aa803f001c00c808700a6020c342401b8032021c023801b003e01c4050952b009600a4a4580650aa500a60038023808e03bc049401f808e021c00d80070026011c00e800f00160044ab2989f0d3e07c4017401b80ae201c034843100fe555c2b994df06765d3c00d80810baa1204026401b80320a32009c0190052004c03a80a1292a007a009c0070026011c01a8028802700a401180e10026021c19d80230121004e00380870052008c41594df002600ec20b801b291900ee0038029008e537c03a803580de0132014c0570032001c0118087008e00a401a800b00da02cc1c58383071a573c1aa803b05de06a407d88c12dd100ee9ed8055003d00d6023801d003202ac014802300d2185c0bb80e32f020ebc04a80a7008229ca014c0870046011c0328029011a087cab2861701c60a7a014c057000e002c036803b04a60e0c1c6829b2dd2) (q (ReplayFast.packedGroup 4 0x240548031057a4a5493987b90f7a01dc6a480831a3500260018013008e00145f282d324110006009800300fa011c000801d0012008c03482d3057a2f940188503008a005c00c8036800b000c01a80410029000e012801b003e004c018800d000600a430181a1005a062c01381a5110200ac00293190f665832016c013003a00c400183d1008e018a00fc013003600c40128003003e0f4400e8009009e018a00fc01b00620094006806b0342062c013801f000b004c00180290c06069496288cb003a0b540028c5d0f7a01948c340058006001402f83e2804f000c0b88c5d000a31ba00fc0130f66201c00180290c0606944409319004e007c27e82bd0ab5009e22d8027000600a4020934c804f01dc001401b803a009400d800d004d00ae0158002804f004c0018065008e009c169802b98f2001465f402780060b54014913b004600ac01d401b804a002400bc503012e006c0218016804b000c079802d0039000e00680030039005e0328016800731dc0018cb3073a61bc4688953002600e401e4003802632cc0d0800d18ee00241db839d044632a4b928003189a035c0c14023802600d417c401380fa004c5f68cb1000a336a010c0590b0600c200cc05b006a0084013802f08c6006402880330182008c4d986a30049001650780048043) (ReplayFast.packedGroup 2 0x194009804700021abc024809901a2000c003974f004200740798005006202a400482d3019a205c65440098026001400080d10132000cba7804701e6007400380110d3e002c1168049252a49cc948800f23990016009800101a20264001974f008e03cc003803e8007004c001800101a202640248047000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37385 : (runProg 6 (evenMask 217) (s37385,get4 s37385 0) p37385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h100 h103 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3105,(R (R Z6456 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z934,(R (R (R Z4109 u12 12) u76 76) u124 124),(R (R Z7655 u24 24) u88 88),Z934⟩,⟨Z1723,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1723,Z1723⟩,⟨(R u45 Z2396 45),Z5489,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3463,Z6793,(R u65 Z130 65)⟩,⟨Z1113,(R Z4416 u126 126),Z7777,Z1113⟩,⟨Z1951,(R (R (R Z5009 u12 12) u76 76) u124 124),Z1951,Z1951⟩,⟨Z2574,(R (R Z5684 u103 103) u124 124),Z2574,Z2574⟩⟩,⟨⟨Z343,Z3691,Z6989,Z343⟩,⟨Z1346,(R Z4668 u126 126),Z1346,Z1346⟩,⟨Z2107,Z5223,Z2107,Z2107⟩,⟨Z2755,(R Z5808 u124 124),Z2755,Z2755⟩⟩,⟨⟨Z556,Z3874,Z7370,Z556⟩,⟨(R u29 Z1483 29),Z4827,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2238,(R Z5338 u126 126),Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z6052,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3237,Z6524,(R u65 Z26 65)⟩,⟨Z982,Z4204,(R (R Z7676 u24 24) u88 88),Z982⟩,⟨Z1788,(R (R Z4961 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u128 Z2469 128),Z5531,(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3527,(R (R Z6824 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1145 u88 88),(R Z4484 u103 103),Z7818,(R Z1145 u88 88)⟩,⟨Z1972,(R (R Z5025 u12 12) u76 76),Z1972,Z1972⟩,⟨(R u113 Z2612 113),(R Z5725 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3760,(R (R Z7112 u24 24) u88 88),(R (R Z378 u16 16) u24 24)⟩,⟨Z1374,(R (R Z4736 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2164,Z5253,Z2164,Z2164⟩,⟨Z2787,(R (R (R Z5835 u103 103) u124 124) u126 126),Z2787,Z2787⟩⟩,⟨⟨Z724,Z3992,(R (R Z7505 u24 24) u88 88),Z724⟩,⟨(R u29 Z1507 29),(R Z4861 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2266 u12 12),Z5366,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2970,Z6172,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R (R Z3316 u124 124) u126 126) 128),Z6596,(R u1 Z44 1)⟩,⟨Z1009,Z4252,Z7709,Z1009⟩,⟨Z1826,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2510 113),Z5572,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z260,Z3589,Z6848,Z260⟩,⟨(R Z1195 u88 88),(R (R Z4559 u100 100) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2033,(R (R Z5041 u12 12) u76 76),Z2033,Z2033⟩,⟨Z2649,(R (R Z5758 u100 100) u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z421 1),Z3811,Z7148,(R u1 Z421 1)⟩,⟨Z1408,Z4769,Z1408,Z1408⟩,⟨Z2186,(R Z5287 u103 103),Z2186,Z2186⟩,⟨(R Z2834 u103 103),(R Z5855 u126 126),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4065 u12 12) u76 76),(R (R Z7572 u24 24) u88 88),(R u80 Z812 80)⟩,⟨(R u29 Z1567 29),(R Z4895 u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2313 109),(R (R Z5395 u103 103) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,(R (R Z6248 u24 24) u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,Z6680,(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),(R Z4338 u103 103),Z7741,(R Z1040 u88 88)⟩,⟨(R u45 Z1885 45),(R (R Z4993 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2527 49),Z5633,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,Z3642,Z6875,Z292⟩,⟨Z1307,Z4604,Z1307,Z1307⟩,⟨Z2049,Z5193,Z2049,Z2049⟩,⟨(R u113 Z2713 113),(R (R Z5783 u100 100) u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3849,Z7323,(R u78 Z503 78)⟩,⟨Z1440,(R Z4791 u103 103),Z1440,Z1440⟩,⟨Z2218,(R Z5305 u126 126),Z2218,Z2218⟩,⟨(R u128 Z2868 128),Z5968,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z894,(R (R (R Z4089 u12 12) u76 76) u103 103),(R (R Z7637 u24 24) u88 88),Z894⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4928 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2335 45),(R Z5456 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3049 u124 124),Z6388,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3150 93) 109),(R (R Z6472 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z959,(R (R (R Z4113 u12 12) u76 76) u126 126),(R (R Z7660 u24 24) u88 88),Z959⟩,⟨Z1737,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1737,Z1737⟩,⟨(R u109 Z2411 109),(R Z5497 u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z148,Z3489,Z6801,Z148⟩,⟨(R Z1118 u24 24),Z4436,Z7783,(R Z1118 u24 24)⟩,⟨Z1957,(R (R (R (R Z5013 u12 12) u76 76) u100 100) u103 103),Z1957,Z1957⟩,⟨(R u49 Z2578 49),(R Z5695 u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3716,Z7011,(R Z350 u103 103)⟩,⟨Z1350,(R Z4699 u124 124),Z1350,Z1350⟩,⟨(R u109 Z2121 109),Z5231,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2764,(R Z5818 u103 103),Z2764,Z2764⟩⟩,⟨⟨(R Z560 u76 76),Z3878,Z7377,(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R Z4836 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2242,Z5343,Z2242,Z2242⟩,⟨Z2946,Z6072,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3245 128),Z6544,(R u65 Z30 65)⟩,⟨Z986,(R Z4216 u100 100),Z7688,Z986⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z4965 u12 12) u76 76),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u128 Z2478 128),(R (R Z5543 u100 100) u103 103),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3536,Z6829,(R (R Z193 u76 76) u100 100)⟩,⟨Z1160,Z4498,Z7823,Z1160⟩,⟨Z1976,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1976,Z1976⟩,⟨(R u113 Z2616 113),(R (R Z5730 u103 103) u126 126),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z383,Z3764,(R (R Z7116 u24 24) u88 88),Z383⟩,⟨Z1383,(R (R Z4740 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2171,Z5261,Z2171,Z2171⟩,⟨Z2801,(R Z5840 u124 124),Z2801,Z2801⟩⟩,⟨⟨(R Z748 u16 16),(R Z4020 u103 103),(R (R Z7509 u24 24) u88 88),(R Z748 u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z4866 u100 100) u126 126),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5374 u100 100) u103 103),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6192,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,Z6620,(R u65 Z64 65)⟩,⟨Z1019,(R Z4276 u100 100),Z7715,Z1019⟩,⟨Z1830,(R (R (R Z4981 u12 12) u76 76) u100 100),Z1830,Z1830⟩,⟨(R u113 Z2514 113),(R Z5578 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3613,Z6853,Z277⟩,⟨(R Z1199 u88 88),(R Z4568 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2037,(R (R (R Z5045 u12 12) u76 76) u126 126),Z2037,Z2037⟩,⟨Z2653,(R (R Z5763 u100 100) u103 103),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7154,(R u65 Z447 65)⟩,⟨Z1412,(R Z4774 u100 100),Z1412,Z1412⟩,⟨Z2197,(R Z5291 u103 103),Z2197,Z2197⟩,⟨(R Z2838 u103 103),(R (R Z5860 u124 124) u126 126),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4071 u12 12) u76 76),Z7585,(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1581 93),(R Z4899 u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),(R Z5405 u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3021,Z6264,Z3021,Z3021⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3392,(R (R Z6719 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),Z4356,Z7748,(R u29 Z1057 29)⟩,⟨(R Z1920 u103 103),(R (R Z4997 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2531 49),(R Z5645 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z304,Z3649,(R (R Z6947 u24 24) u88 88),Z304⟩,⟨Z1327,(R Z4616 u126 126),Z1327,Z1327⟩,⟨Z2054,Z5203,Z2054,Z2054⟩,⟨(R u113 Z2726 113),(R (R Z5787 u100 100) u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z3855,(R (R Z7335 u24 24) u88 88),Z512⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4797 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2222,(R (R Z5310 u124 124) u126 126),Z2222,Z2222⟩,⟨(R u128 Z2874 128),Z5988,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z921,(R (R Z4094 u12 12) u76 76),(R (R Z7641 u24 24) u88 88),Z921⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z4932 u12 12) u76 76),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5464 u100 100),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3055,Z6408,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3181 u64 64),(R (R Z6488 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z968,(R (R Z4118 u12 12) u76 76),(R (R Z7664 u24 24) u88 88),Z968⟩,⟨(R Z1759 u100 100),(R (R Z4953 u12 12) u76 76),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u109 Z2424 109),Z5502,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3498,Z6812,(R Z163 u12 12)⟩,⟨Z1127,(R Z4458 u124 124),Z7799,Z1127⟩,⟨Z1963,(R (R (R Z5017 u12 12) u76 76) u100 100),Z1963,Z1963⟩,⟨(R u49 Z2588 49),(R Z5699 u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z3729,Z7091,Z354⟩,⟨Z1356,Z4708,Z1356,Z1356⟩,⟨Z2136,Z5241,Z2136,Z2136⟩,⟨Z2776,(R Z5824 u103 103),Z2776,Z2776⟩⟩,⟨⟨Z564,Z3882,(R (R Z7489 u24 24) u88 88),Z564⟩,⟨(R u93 Z1493 93),Z4844,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2248,(R Z5350 u126 126),Z2248,Z2248⟩,⟨Z2953,Z6092,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3299 128),Z6560,(R u1 Z36 1)⟩,⟨Z992,Z4232,Z7697,Z992⟩,⟨(R Z1817 u103 103),(R (R (R Z4969 u12 12) u76 76) u100 100),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2490 49),Z5554,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,Z6833,(R u65 Z226 65)⟩,⟨(R Z1170 u24 24),Z4512,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1989,(R (R (R (R Z5033 u12 12) u76 76) u103 103) u124 124),Z1989,Z1989⟩,⟨Z2633,(R Z5736 u126 126),Z2633,Z2633⟩⟩,⟨⟨(R u80 Z390 80),Z3773,Z7128,(R u80 Z390 80)⟩,⟨Z1396,(R (R Z4744 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2177,(R (R Z5275 u100 100) u126 126),Z2177,Z2177⟩,⟨Z2810,(R Z5844 u124 124),Z2810,Z2810⟩⟩,⟨⟨(R u80 Z757 80),(R Z4044 u126 126),Z7533,(R u80 Z757 80)⟩,⟨Z1553,(R Z4874 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2298 45),(R Z5378 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6208,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,Z6640,(R u65 Z68 65)⟩,⟨Z1029,Z4296,Z7727,Z1029⟩,⟨Z1834,(R (R Z4985 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R Z5605 u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3617,Z6859,(R u78 Z284 78)⟩,⟨(R u29 Z1267 29),(R (R Z4578 u100 100) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,(R (R (R Z5049 u12 12) u76 76) u126 126),Z2041,Z2041⟩,⟨(R (R Z2675 u100 100) u124 124),(R (R Z5767 u100 100) u103 103),(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3827,(R (R Z7230 u24 24) u88 88),(R (R Z481 u12 12) u14 14)⟩,⟨Z1418,Z4779,Z1418,Z1418⟩,⟨Z2205,(R Z5296 u126 126),Z2205,Z2205⟩,⟨Z2843,(R Z5867 u124 124),Z2843,Z2843⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4078 u12 12) u76 76),Z7612,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R Z4903 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2323 109),Z5411,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,Z6280,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3399,Z6740,(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4366,Z7760,(R u93 Z1077 93)⟩,⟨Z1937,(R (R Z5001 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2551 113),(R Z5665 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,Z3675,(R (R Z6973 u24 24) u88 88),Z314⟩,⟨Z1333,(R Z4636 u103 103),Z1333,Z1333⟩,⟨Z2076,Z5207,Z2076,Z2076⟩,⟨Z2743,(R Z5792 u103 103),Z2743,Z2743⟩⟩,⟨⟨Z531,Z3859,(R (R Z7341 u24 24) u88 88),Z531⟩,⟨(R u29 Z1469 29),Z4814,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2229,Z5315,Z2229,Z2229⟩,⟨(R u128 Z2883 128),Z6004,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z925,(R (R Z4100 u12 12) u76 76),(R (R Z7646 u24 24) u88 88),Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4936 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,(R (R Z5470 u100 100) u124 124),Z2382,Z2382⟩,⟨Z3062,Z6424,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),Z6508,(R u65 Z22 65)⟩,⟨Z972,Z4194,(R (R Z7669 u24 24) u88 88),Z972⟩,⟨Z1763,(R (R Z4957 u12 12) u76 76),Z1763,Z1763⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5524 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3505,(R (R Z6820 u24 24) u88 88),(R Z167 u12 12)⟩,⟨Z1140,Z4478,Z7804,Z1140⟩,⟨Z1967,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1967,Z1967⟩,⟨(R u113 Z2602 113),(R Z5717 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3737,(R (R Z7108 u24 24) u88 88),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,(R Z4730 u126 126),Z1360,Z1360⟩,⟨Z2152,Z5249,Z2152,Z2152⟩,⟨Z2783,(R Z5828 u103 103),Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3886,(R (R Z7501 u24 24) u88 88),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1501 29),(R Z4856 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2256,(R Z5360 u124 124),Z2256,Z2256⟩,⟨Z2962,Z6132,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R (R Z3312 u124 124) u126 126) 128),Z6580,(R u1 Z40 1)⟩,⟨Z999,(R Z4243 u124 124),Z7703,Z999⟩,⟨Z1822,(R (R Z4973 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2506 113),(R Z5562 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3578,Z6841,(R u65 Z239 65)⟩,⟨Z1186,Z4536,Z1186,Z1186⟩,⟨Z2001,(R (R Z5037 u12 12) u76 76),Z2001,Z2001⟩,⟨Z2645,(R (R Z5753 u100 100) u103 103),Z2645,Z2645⟩⟩,⟨⟨(R Z402 u88 88),Z3795,Z7139,(R Z402 u88 88)⟩,⟨Z1403,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1403,Z1403⟩,⟨Z2182,(R Z5282 u124 124),Z2182,Z2182⟩,⟨Z2820,(R Z5851 u124 124),Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R Z4058 u12 12) u76 76),(R (R Z7568 u24 24) u88 88),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1557 29),(R (R Z4881 u103 103) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2303 45),Z5385,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3005,Z6224,Z3005,Z3005⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z6660,Z88⟩,⟨(R Z1036 u88 88),Z4322,Z7735,(R Z1036 u88 88)⟩,⟨Z1838,(R (R (R Z4989 u12 12) u76 76) u126 126),Z1838,Z1838⟩,⟨(R u49 Z2523 49),(R Z5611 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3632,Z6866,(R u78 Z288 78)⟩,⟨(R u93 Z1292 93),(R Z4588 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R (R Z5053 u12 12) u76 76),Z2045,Z2045⟩,⟨(R (R Z2679 u100 100) u124 124),(R (R Z5777 u100 100) u126 126),(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R u78 Z491 78),Z3842,Z7267,(R u78 Z491 78)⟩,⟨Z1426,Z4783,Z1426,Z1426⟩,⟨Z2211,(R Z5301 u126 126),Z2211,Z2211⟩,⟨(R (R Z2864 u24 24) u64 64),Z5938,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4082 u12 12) u76 76) u100 100),(R (R Z7633 u24 24) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R Z4924 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z5438,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,Z6360,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3428,Z6766,(R u65 Z126 65)⟩,⟨Z1095,(R Z4391 u103 103),Z7772,Z1095⟩,⟨Z1946,(R (R Z5005 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2555 113),(R (R Z5670 u100 100) u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,Z3684,(R (R Z6979 u24 24) u88 88),Z329⟩,⟨Z1342,(R Z4648 u103 103),Z1342,Z1342⟩,⟨(R (R Z2081 u100 100) u103 103),Z5217,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2750,(R Z5800 u126 126),Z2750,Z2750⟩⟩,⟨⟨Z550,Z3864,Z7351,Z550⟩,⟨(R u29 Z1474 29),Z4822,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2234,Z5327,Z2234,Z2234⟩,⟨(R u49 Z2901 49),Z6020,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z930,(R (R Z4104 u12 12) u76 76),(R (R Z7650 u24 24) u88 88),Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4940 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2386 45),(R Z5481 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3072,Z6440,Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3115 29) 45),(R (R Z6460 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z936,(R (R (R Z4110 u12 12) u76 76) u124 124),(R (R Z7656 u24 24) u88 88),Z936⟩,⟨Z1733,(R (R Z4946 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u45 Z2397 45),Z5490,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z139,Z3464,(R (R Z6794 u24 24) u88 88),Z139⟩,⟨Z1114,Z4420,Z7778,Z1114⟩,⟨Z1953,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1953,Z1953⟩,⟨Z2575,(R (R Z5685 u103 103) u126 126),Z2575,Z2575⟩⟩,⟨⟨Z347,Z3704,Z6992,Z347⟩,⟨Z1347,(R Z4688 u126 126),Z1347,Z1347⟩,⟨(R u109 Z2110 109),(R Z5227 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2757,(R Z5809 u126 126),Z2757,Z2757⟩⟩,⟨⟨Z557,Z3875,Z7371,Z557⟩,⟨(R u93 Z1484 93),Z4831,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2239,Z5339,Z2239,Z2239⟩,⟨(R u113 Z2934 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3242 128),Z6528,(R u65 Z27 65)⟩,⟨Z983,Z4206,(R (R Z7678 u24 24) u88 88),Z983⟩,⟨Z1789,(R (R Z4962 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u80 Z2470 80),(R Z5539 u124 124),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R Z190 u100 100),Z3528,(R (R Z6825 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1146,Z4492,Z7819,Z1146⟩,⟨Z1973,(R (R (R Z5026 u12 12) u76 76) u124 124),Z1973,Z1973⟩,⟨(R u113 Z2613 113),(R Z5726 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3761,(R (R Z7113 u24 24) u88 88),(R (R Z379 u16 16) u24 24)⟩,⟨Z1376,(R (R Z4737 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2165,(R Z5255 u124 124),Z2165,Z2165⟩,⟨Z2795,(R (R Z5836 u103 103) u124 124),Z2795,Z2795⟩⟩,⟨⟨(R Z745 u16 16),Z3996,(R (R Z7506 u24 24) u88 88),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R Z4863 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2269,(R Z5370 u124 124),Z2269,Z2269⟩,⟨Z2982,Z6180,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3318,Z6604,(R u1 Z45 1)⟩,⟨(R Z1011 u24 24),Z4256,Z7710,(R Z1011 u24 24)⟩,⟨Z1827,(R (R Z4978 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z5573,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3591,Z6849,Z263⟩,⟨(R Z1196 u88 88),(R (R Z4560 u100 100) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2034,(R (R Z5042 u12 12) u76 76),Z2034,Z2034⟩,⟨Z2650,(R Z5760 u100 100),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z434 65),Z3813,Z7150,(R u65 Z434 65)⟩,⟨Z1409,Z4770,Z1409,Z1409⟩,⟨Z2187,(R Z5288 u103 103),Z2187,Z2187⟩,⟨Z2835,Z5856,Z2835,Z2835⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4066 u12 12) u76 76),(R (R Z7573 u24 24) u88 88),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),(R Z4896 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2314 109),Z5398,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,Z6252,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,Z6692,(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),(R Z4340 u103 103),Z7742,(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2528 49),Z5638,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3644,(R (R Z6889 u24 24) u88 88),(R u78 Z293 78)⟩,⟨Z1321,Z4608,Z1321,Z1321⟩,⟨Z2050,Z5194,Z2050,Z2050⟩,⟨(R u113 Z2714 113),(R (R Z5784 u100 100) u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z504 78),Z3850,(R (R Z7332 u24 24) u88 88),(R u78 Z504 78)⟩,⟨Z1441,Z4794,Z1441,Z1441⟩,⟨Z2219,Z5306,Z2219,Z2219⟩,⟨Z2869,Z5976,Z2869,Z2869⟩⟩,⟨⟨Z906,(R (R (R Z4090 u12 12) u76 76) u103 103),(R (R Z7638 u24 24) u88 88),Z906⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z4929 u12 12) u76 76) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2337 45),Z5458,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3050 u124 124),Z6392,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3151 93) 109),(R (R Z6476 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z960,(R (R (R Z4114 u12 12) u76 76) u126 126),(R (R Z7661 u24 24) u88 88),Z960⟩,⟨Z1755,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1755,Z1755⟩,⟨(R u109 Z2412 109),Z5499,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z154,Z3493,(R (R Z6806 u24 24) u88 88),Z154⟩,⟨(R Z1119 u24 24),(R Z4438 u103 103),Z7785,(R Z1119 u24 24)⟩,⟨Z1960,(R (R (R Z5014 u12 12) u76 76) u100 100),Z1960,Z1960⟩,⟨(R u49 Z2579 49),(R Z5696 u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3719,Z7017,(R Z351 u103 103)⟩,⟨Z1353,(R Z4700 u124 124),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z5232 u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2770,(R (R Z5821 u103 103) u126 126),Z2770,Z2770⟩⟩,⟨⟨(R Z561 u76 76),Z3879,Z7378,(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z4838,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2243,Z5345,Z2243,Z2243⟩,⟨Z2947,Z6076,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3246 128),Z6548,(R u65 Z31 65)⟩,⟨Z988,Z4220,Z7689,Z988⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z4966 u12 12) u76 76),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u80 Z2479 80),(R Z5545 u100 100),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,Z6830,(R u1 Z195 1)⟩,⟨Z1161,(R Z4504 u124 124),Z7824,Z1161⟩,⟨Z1983,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1983,Z1983⟩,⟨(R u113 Z2617 113),(R Z5731 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3765,Z7120,(R u80 Z384 80)⟩,⟨Z1386,(R (R (R Z4741 u12 12) u76 76) u100 100),Z1386,Z1386⟩,⟨Z2173,Z5262,Z2173,Z2173⟩,⟨Z2802,(R Z5841 u126 126),Z2802,Z2802⟩⟩,⟨⟨Z750,Z4028,(R (R Z7510 u24 24) u88 88),Z750⟩,⟨(R u93 Z1531 93),(R Z4868 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5375 u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6196,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z6624,(R u65 Z65 65)⟩,⟨Z1023,Z4280,Z7716,Z1023⟩,⟨Z1831,(R (R Z4982 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2515 113),(R Z5588 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3614,Z6856,(R u78 Z281 78)⟩,⟨Z1200,(R Z4575 u100 100),Z1200,Z1200⟩,⟨Z2038,(R (R Z5046 u12 12) u76 76),Z2038,Z2038⟩,⟨Z2654,(R (R Z5764 u100 100) u103 103),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z452 65),Z3823,Z7155,(R u65 Z452 65)⟩,⟨Z1413,Z4775,Z1413,Z1413⟩,⟨Z2198,Z5292,Z2198,Z2198⟩,⟨(R Z2839 u103 103),(R Z5863 u124 124),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z823 80),(R (R Z4073 u12 12) u76 76),Z7592,(R u80 Z823 80)⟩,⟨(R u93 Z1583 93),Z4900,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2319 109),Z5408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,Z6268,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3393,Z6723,(R u1 Z103 1)⟩,⟨Z1065,(R Z4360 u124 124),Z7749,Z1065⟩,⟨Z1924,(R (R Z4998 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2532 49),(R Z5655 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3651,(R (R Z6959 u24 24) u88 88),Z308⟩,⟨Z1328,Z4620,Z1328,Z1328⟩,⟨Z2070,Z5204,Z2070,Z2070⟩,⟨Z2731,(R (R Z5788 u100 100) u126 126),Z2731,Z2731⟩⟩,⟨⟨Z524,Z3856,(R (R Z7336 u24 24) u88 88),Z524⟩,⟨(R (R Z1464 u76 76) u124 124),Z4802,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2223,(R Z5311 u124 124),Z2223,Z2223⟩,⟨(R u128 Z2877 128),Z5992,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z922,(R (R Z4096 u12 12) u76 76),(R (R Z7643 u24 24) u88 88),Z922⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z4933 u12 12) u76 76),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2360 109),(R (R Z5465 u100 100) u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3056,Z6412,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3182 u64 64),Z6496,(R u65 Z19 65)⟩,⟨Z969,(R (R Z4119 u12 12) u76 76),(R (R Z7665 u24 24) u88 88),Z969⟩,⟨(R Z1760 u100 100),(R (R Z4954 u12 12) u76 76),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2435,(R Z5503 u124 124),Z2435,Z2435⟩⟩,⟨⟨Z164,Z3500,Z6813,Z164⟩,⟨Z1128,(R Z4462 u126 126),Z7800,Z1128⟩,⟨Z1964,(R (R (R (R Z5018 u12 12) u76 76) u100 100) u124 124),Z1964,Z1964⟩,⟨(R u49 Z2589 49),Z5701,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,Z3732,(R (R Z7095 u24 24) u88 88),Z357⟩,⟨Z1357,(R Z4716 u126 126),Z1357,Z1357⟩,⟨Z2144,Z5242,Z2144,Z2144⟩,⟨Z2779,(R (R Z5825 u103 103) u124 124),Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3883,Z7490,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z4847 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2250,Z5351,Z2250,Z2250⟩,⟨Z2958,Z6096,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 Z3300 128),Z6564,(R u1 Z37 1)⟩,⟨Z993,Z4234,Z7698,Z993⟩,⟨Z1819,(R (R Z4970 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2497 49),(R Z5557 u126 126),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z6836,(R u65 Z227 65)⟩,⟨(R Z1171 u24 24),Z4519,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1993,(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),Z1993,Z1993⟩,⟨Z2639,Z5739,Z2639,Z2639⟩⟩,⟨⟨Z392,Z3774,Z7132,Z392⟩,⟨Z1400,(R (R Z4745 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2178,(R Z5276 u100 100),Z2178,Z2178⟩,⟨Z2815,(R Z5845 u126 126),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4054 u12 12) u76 76),Z7547,(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z4875,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2299 45),(R (R Z5379 u100 100) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z6212,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3335,Z6644,(R u65 Z69 65)⟩,⟨Z1030,(R Z4308 u126 126),Z7730,Z1030⟩,⟨Z1835,(R (R Z4986 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2519 113),(R Z5606 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z285,Z3618,Z6860,Z285⟩,⟨(R u93 Z1281 93),(R (R Z4580 u100 100) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,(R (R Z5050 u12 12) u76 76),Z2042,Z2042⟩,⟨(R Z2676 u124 124),(R (R Z5771 u100 100) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3829,(R (R Z7233 u24 24) u88 88),(R (R Z482 u12 12) u14 14)⟩,⟨Z1420,Z4780,Z1420,Z1420⟩,⟨Z2206,Z5298,Z2206,Z2206⟩,⟨Z2846,(R Z5868 u126 126),Z2846,Z2846⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4079 u12 12) u76 76),Z7613,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z4921 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2325 109),(R (R Z5415 u124 124) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6284,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z6743,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4368,Z7769,(R u93 Z1082 93)⟩,⟨Z1940,(R (R (R Z5002 u12 12) u76 76) u100 100),Z1940,Z1940⟩,⟨(R u113 Z2552 113),(R Z5666 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z320,Z3677,(R (R Z6974 u24 24) u88 88),Z320⟩,⟨Z1335,(R (R Z4640 u103 103) u124 124),Z1335,Z1335⟩,⟨(R (R Z2077 u100 100) u103 103),Z5211,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2746,(R (R Z5793 u103 103) u124 124),Z2746,Z2746⟩⟩,⟨⟨(R Z533 u12 12),Z3860,Z7344,(R Z533 u12 12)⟩,⟨(R u29 Z1470 29),(R Z4816 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2230,Z5316,Z2230,Z2230⟩,⟨(R Z2889 u88 88),Z6008,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z926,(R (R Z4101 u12 12) u76 76),(R (R Z7647 u24 24) u88 88),Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4937 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),(R (R Z5471 u100 100) u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3066,Z6428,Z3066,Z3066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3233 u64 64),Z6512,(R u65 Z23 65)⟩,⟨Z979,Z4196,(R (R Z7671 u24 24) u88 88),Z979⟩,⟨Z1765,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨(R (R Z2459 u16 16) u64 64),Z5526,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z173,Z3506,(R (R Z6821 u24 24) u88 88),Z173⟩,⟨(R Z1142 u88 88),Z4480,Z7805,(R Z1142 u88 88)⟩,⟨Z1968,(R (R Z5022 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u113 Z2603 113),Z5720,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3756,(R (R Z7109 u24 24) u88 88),(R Z375 u16 16)⟩,⟨Z1368,(R Z4732 u126 126),Z1368,Z1368⟩,⟨Z2156,(R Z5250 u103 103),Z2156,Z2156⟩,⟨(R Z2784 u126 126),(R (R Z5829 u103 103) u124 124),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z3974 u12 12) u76 76),(R (R Z7502 u24 24) u88 88),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1502 29),(R Z4857 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2259,(R Z5361 u126 126),Z2259,Z2259⟩,⟨Z2964,Z6136,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R (R Z3313 u124 124) u126 126) 128),Z6584,(R u1 Z41 1)⟩,⟨Z1003,(R Z4244 u124 124),Z7705,Z1003⟩,⟨Z1823,(R (R Z4974 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2507 113),(R (R Z5563 u103 103) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3579,Z6842,(R Z244 u77 77)⟩,⟨Z1187,(R Z4543 u124 124),Z1187,Z1187⟩,⟨Z2002,(R (R Z5038 u12 12) u76 76),Z2002,Z2002⟩,⟨Z2646,(R Z5754 u100 100),Z2646,Z2646⟩⟩,⟨⟨Z406,Z3797,Z7145,Z406⟩,⟨Z1404,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1404,Z1404⟩,⟨Z2183,(R Z5283 u126 126),Z2183,Z2183⟩,⟨Z2822,(R Z5852 u126 126),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4061 u12 12) u76 76),(R (R Z7569 u24 24) u88 88),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1564 29),(R Z4882 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2304 45),(R Z5392 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3006,Z6228,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,Z6664,(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z4324,Z7736,(R Z1037 u88 88)⟩,⟨Z1871,(R (R Z4990 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2524 49),(R (R Z5614 u100 100) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3633,Z6869,Z289⟩,⟨(R u93 Z1293 93),(R Z4592 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),Z2046,Z2046⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z5778 u100 100),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨(R u78 Z492 78),Z3843,Z7273,(R u78 Z492 78)⟩,⟨Z1428,Z4785,Z1428,Z1428⟩,⟨Z2212,Z5302,Z2212,Z2212⟩,⟨(R (R Z2865 u24 24) u64 64),Z5956,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4084 u12 12) u76 76) u100 100),(R (R Z7634 u24 24) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4925 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2331 45),(R Z5441 u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3046 u124 124),Z6364,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3430,(R (R Z6767 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1101,(R Z4392 u103 103),Z7773,Z1101⟩,⟨Z1947,(R (R Z5006 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u113 Z2556 113),(R Z5671 u100 100),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z332,Z3688,(R (R Z6980 u24 24) u88 88),Z332⟩,⟨Z1343,Z4656,Z1343,Z1343⟩,⟨(R Z2082 u100 100),(R Z5219 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2751,Z5802,Z2751,Z2751⟩⟩,⟨⟨Z551,Z3866,Z7357,Z551⟩,⟨(R u29 Z1475 29),(R Z4823 u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2235,(R Z5330 u100 100),Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6024,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z931,(R (R Z4105 u12 12) u76 76),(R (R Z7652 u24 24) u88 88),Z931⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4941 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2393 45),(R Z5483 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3075 u64 64),Z6444,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u45 (R u29 Z3121 29) 45),(R (R Z6464 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z941,(R (R (R Z4111 u12 12) u76 76) u124 124),(R (R Z7657 u24 24) u88 88),Z941⟩,⟨Z1735,(R (R Z4947 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u45 Z2398 45),(R Z5491 u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z141,Z3465,Z6795,Z141⟩,⟨(R Z1116 u24 24),Z4427,Z7779,(R Z1116 u24 24)⟩,⟨Z1954,(R (R Z5011 u12 12) u76 76),Z1954,Z1954⟩,⟨(R u49 Z2576 49),Z5693,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3708,Z7009,(R Z348 u103 103)⟩,⟨Z1348,Z4696,Z1348,Z1348⟩,⟨(R u109 Z2115 109),Z5229,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2759,(R Z5811 u124 124),Z2759,Z2759⟩⟩,⟨⟨Z558,Z3876,Z7372,Z558⟩,⟨(R u93 Z1485 93),Z4834,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2240,Z5340,Z2240,Z2240⟩,⟨(R u113 Z2939 113),Z6060,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3243 128),Z6536,(R u65 Z28 65)⟩,⟨Z984,Z4208,(R (R Z7679 u24 24) u88 88),Z984⟩,⟨Z1791,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1791,Z1791⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5541,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3531,(R (R Z6826 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1147 u88 88),Z4494,Z7820,(R Z1147 u88 88)⟩,⟨Z1974,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1974,Z1974⟩,⟨(R u113 Z2614 113),(R Z5727 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z380,Z3762,(R (R Z7114 u24 24) u88 88),Z380⟩,⟨Z1380,(R (R Z4738 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2166,(R Z5256 u126 126),Z2166,Z2166⟩,⟨Z2796,(R (R Z5837 u103 103) u126 126),Z2796,Z2796⟩⟩,⟨⟨(R Z746 u16 16),(R Z4012 u100 100),(R (R Z7507 u24 24) u88 88),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R Z4864 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5371 u126 126),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2992,Z6184,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3319,Z6608,(R u65 Z62 65)⟩,⟨Z1017,(R Z4273 u100 100),Z7712,Z1017⟩,⟨Z1828,(R (R Z4979 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R Z5575 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3594,Z6850,(R u78 Z275 78)⟩,⟨(R Z1197 u88 88),(R Z4564 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2035,(R (R Z5043 u12 12) u76 76),Z2035,Z2035⟩,⟨Z2651,(R (R Z5761 u100 100) u103 103),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z440 65),Z3818,Z7152,(R u65 Z440 65)⟩,⟨Z1410,Z4771,Z1410,Z1410⟩,⟨Z2188,(R (R Z5289 u103 103) u124 124),Z2188,Z2188⟩,⟨(R Z2836 u103 103),(R Z5858 u126 126),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4068 u12 12) u76 76),(R (R Z7576 u24 24) u88 88),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u29 Z1569 29),Z4897,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2315 109),(R Z5400 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3017,Z6256,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,Z6696,(R u1 Z100 1)⟩,⟨Z1042,Z4350,Z7743,Z1042⟩,⟨(R u109 Z1906 109),(R (R Z4995 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2529 49),(R Z5640 u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3645,(R (R Z6920 u24 24) u88 88),Z296⟩,⟨Z1322,(R Z4610 u124 124),Z1322,Z1322⟩,⟨Z2052,Z5195,Z2052,Z2052⟩,⟨(R u113 Z2719 113),(R Z5785 u100 100),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z505,Z3852,(R (R Z7333 u24 24) u88 88),Z505⟩,⟨Z1444,Z4795,Z1444,Z1444⟩,⟨Z2220,(R Z5307 u124 124),Z2220,Z2220⟩,⟨(R u128 Z2871 128),Z5980,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z907,(R (R (R Z4091 u12 12) u76 76) u103 103),(R (R Z7639 u24 24) u88 88),Z907⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4930 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2356 109),Z5459,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3051,Z6396,Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3179 u64 64),(R (R Z6480 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z962,(R (R (R Z4115 u12 12) u76 76) u126 126),(R (R Z7662 u24 24) u88 88),Z962⟩,⟨Z1756,(R (R Z4951 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u109 Z2420 109),(R Z5500 u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z160,Z3495,Z6807,Z160⟩,⟨Z1120,(R Z4440 u103 103),Z7797,Z1120⟩,⟨Z1961,(R (R (R Z5015 u12 12) u76 76) u100 100),Z1961,Z1961⟩,⟨(R u49 Z2586 49),Z5697,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3722,(R (R Z7056 u24 24) u88 88),(R Z352 u103 103)⟩,⟨Z1354,(R Z4702 u126 126),Z1354,Z1354⟩,⟨(R u109 Z2128 109),(R Z5233 u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,(R Z5822 u103 103),Z2772,Z2772⟩⟩,⟨⟨(R Z562 u76 76),Z3880,Z7380,(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z4840,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2245,Z5347,Z2245,Z2245⟩,⟨Z2950,Z6080,Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3263,Z6552,(R u65 Z34 65)⟩,⟨Z989,(R Z4224 u103 103),Z7690,Z989⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z4967 u12 12) u76 76),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5547 u100 100),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3542,Z6831,(R u1 Z206 1)⟩,⟨Z1167,(R Z4506 u126 126),Z7830,Z1167⟩,⟨Z1984,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1984,Z1984⟩,⟨Z2626,Z5732,Z2626,Z2626⟩⟩,⟨⟨Z386,Z3767,Z7121,Z386⟩,⟨Z1394,(R (R Z4742 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2175,(R (R Z5269 u100 100) u103 103),Z2175,Z2175⟩,⟨Z2803,Z5842,Z2803,Z2803⟩⟩,⟨⟨(R u80 Z755 80),Z4036,Z7516,(R u80 Z755 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z4872,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5376 u100 100),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R Z2996 u124 124),Z6200,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,Z6632,(R u65 Z66 65)⟩,⟨Z1024,Z4293,Z7720,Z1024⟩,⟨Z1832,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z5592,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3615,Z6857,(R u78 Z282 78)⟩,⟨Z1254,(R Z4576 u100 100),Z1254,Z1254⟩,⟨Z2039,(R (R Z5047 u12 12) u76 76),Z2039,Z2039⟩,⟨Z2661,(R (R (R Z5765 u100 100) u103 103) u124 124),Z2661,Z2661⟩⟩,⟨⟨(R Z455 u77 77),Z3825,(R (R Z7203 u24 24) u88 88),(R Z455 u77 77)⟩,⟨Z1414,(R Z4776 u103 103),Z1414,Z1414⟩,⟨Z2199,Z5294,Z2199,Z2199⟩,⟨Z2840,(R Z5864 u126 126),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4074 u12 12) u76 76),Z7605,(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z4901 u124 124) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),(R Z5409 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3037,Z6272,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3395,Z6726,(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),(R Z4362 u126 126),Z7751,(R u93 Z1070 93)⟩,⟨Z1930,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2549 113),(R Z5660 u124 124),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3671,(R (R Z6971 u24 24) u88 88),Z309⟩,⟨Z1329,(R Z4624 u103 103),Z1329,Z1329⟩,⟨Z2071,(R Z5205 u124 124),Z2071,Z2071⟩,⟨Z2734,(R Z5790 u103 103),Z2734,Z2734⟩⟩,⟨⟨Z525,Z3857,(R (R Z7337 u24 24) u88 88),Z525⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z4803 u100 100),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2224,(R Z5312 u126 126),Z2224,Z2224⟩,⟨Z2878,Z5996,Z2878,Z2878⟩⟩,⟨⟨Z923,(R (R Z4098 u12 12) u76 76),(R (R Z7644 u24 24) u88 88),Z923⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5468 u100 100),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3060,Z6416,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3183,Z6500,(R u65 Z20 65)⟩,⟨Z970,(R (R Z4120 u12 12) u76 76),(R (R Z7667 u24 24) u88 88),Z970⟩,⟨(R Z1761 u100 100),(R (R Z4955 u12 12) u76 76),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2456 u64 64),(R (R Z5506 u124 124) u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3501,(R (R Z6818 u24 24) u88 88),(R Z165 u12 12)⟩,⟨Z1131,(R Z4475 u100 100),Z7801,Z1131⟩,⟨Z1965,(R (R (R (R Z5019 u12 12) u76 76) u100 100) u126 126),Z1965,Z1965⟩,⟨(R u49 Z2590 49),(R Z5707 u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z360,Z3733,Z7099,Z360⟩,⟨Z1358,(R (R Z4722 u124 124) u126 126),Z1358,Z1358⟩,⟨Z2150,Z5246,Z2150,Z2150⟩,⟨(R Z2781 u126 126),(R (R Z5826 u103 103) u126 126),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3884,Z7495,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1497 93),Z4852,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2253,(R Z5353 u100 100),Z2253,Z2253⟩,⟨Z2959,Z6104,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3310 128),Z6572,(R u1 Z38 1)⟩,⟨Z997,Z4236,Z7699,Z997⟩,⟨Z1820,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2502 49),(R Z5560 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,Z6839,(R u65 Z232 65)⟩,⟨(R Z1172 u24 24),(R Z4523 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1996,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1996,Z1996⟩,⟨Z2642,(R Z5740 u124 124),Z2642,Z2642⟩⟩,⟨⟨(R u80 Z394 80),Z3793,Z7137,(R u80 Z394 80)⟩,⟨Z1401,(R (R Z4746 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2179,Z5279,Z2179,Z2179⟩,⟨Z2817,Z5846,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4055 u12 12) u76 76),Z7552,(R u80 Z759 80)⟩,⟨(R u29 Z1555 29),(R Z4879 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2300 45),(R (R Z5380 u100 100) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3000,Z6216,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3337,Z6648,(R u65 Z70 65)⟩,⟨Z1031,Z4314,Z7733,Z1031⟩,⟨Z1836,(R (R Z4987 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2521 113),(R (R Z5609 u100 100) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z286,Z3619,Z6863,Z286⟩,⟨(R u93 Z1286 93),(R (R Z4584 u100 100) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,(R (R (R Z5051 u12 12) u76 76) u124 124),Z2043,Z2043⟩,⟨(R Z2677 u100 100),(R (R Z5772 u100 100) u126 126),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R Z483 u12 12),Z3830,Z7252,(R Z483 u12 12)⟩,⟨Z1422,(R Z4781 u124 124),Z1422,Z1422⟩,⟨Z2209,Z5299,Z2209,Z2209⟩,⟨Z2852,(R (R Z5872 u124 124) u126 126),Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4080 u12 12) u76 76),Z7615,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5416 u124 124),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3043,Z6288,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R (R Z6752 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),(R Z4382 u100 100),Z7770,(R u93 Z1083 93)⟩,⟨Z1943,(R (R Z5003 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2553 113),(R Z5668 u100 100),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z322,Z3679,(R (R Z6975 u24 24) u88 88),Z322⟩,⟨Z1337,(R (R Z4642 u103 103) u126 126),Z1337,Z1337⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z5212 u100 100),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2748,(R (R Z5794 u103 103) u126 126),Z2748,Z2748⟩⟩,⟨⟨(R Z536 u12 12),Z3861,Z7346,(R Z536 u12 12)⟩,⟨(R u29 Z1471 29),(R Z4818 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2232,(R Z5319 u103 103),Z2232,Z2232⟩,⟨Z2893,Z6012,Z2893,Z2893⟩⟩,⟨⟨Z927,(R (R Z4102 u12 12) u76 76),(R (R Z7648 u24 24) u88 88),Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4938 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2384 45),(R Z5472 u100 100),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3067,Z6432,Z3067,Z3067⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),Z6516,(R u65 Z24 65)⟩,⟨Z980,Z4200,(R (R Z7673 u24 24) u88 88),Z980⟩,⟨Z1770,(R (R Z4959 u12 12) u76 76),Z1770,Z1770⟩,⟨(R (R Z2460 u16 16) u64 64),Z5527,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3510,(R (R Z6822 u24 24) u88 88),Z179⟩,⟨(R Z1143 u88 88),(R Z4482 u103 103),Z7808,(R Z1143 u88 88)⟩,⟨Z1969,(R (R Z5023 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u113 Z2604 113),Z5721,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3758,(R (R Z7110 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1369,(R (R Z4734 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2157,Z5251,Z2157,Z2157⟩,⟨(R Z2785 u126 126),(R (R Z5830 u103 103) u126 126),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z3975 u12 12) u76 76),(R (R Z7503 u24 24) u88 88),(R u78 Z715 78)⟩,⟨(R u29 Z1504 29),(R Z4859 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2263,(R Z5363 u100 100),Z2263,Z2263⟩,⟨Z2965,Z6140,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R Z3314 u126 126) 128),Z6588,(R u1 Z42 1)⟩,⟨Z1004,(R Z4246 u126 126),Z7706,Z1004⟩,⟨Z1824,(R (R Z4975 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z5567,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3581,Z6843,Z247⟩,⟨Z1190,(R Z4556 u100 100),Z1190,Z1190⟩,⟨Z2030,(R (R (R Z5039 u12 12) u76 76) u124 124),Z2030,Z2030⟩,⟨Z2647,(R Z5756 u100 100),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z408 1),Z3799,Z7146,(R u1 Z408 1)⟩,⟨Z1406,(R (R Z4750 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2184,(R Z5285 u103 103),Z2184,Z2184⟩,⟨Z2828,Z5853,Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4062 u12 12) u76 76),(R (R Z7570 u24 24) u88 88),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1565 29),(R Z4886 u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2305 45),(R Z5393 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3009,Z6240,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z6668,(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),(R Z4332 u100 100),Z7737,(R Z1038 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z4991 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2525 49),(R Z5616 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3639,Z6871,(R u78 Z290 78)⟩,⟨(R u93 Z1299 93),Z4596,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2047,(R (R (R Z5055 u12 12) u76 76) u124 124),Z2047,Z2047⟩,⟨(R u49 Z2682 49),(R Z5779 u100 100),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,Z3845,(R (R Z7308 u24 24) u88 88),Z495⟩,⟨Z1431,Z4786,Z1431,Z1431⟩,⟨Z2214,Z5303,Z2214,Z2214⟩,⟨(R (R Z2866 u24 24) u64 64),Z5960,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4085 u12 12) u76 76),(R (R Z7635 u24 24) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4926 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R Z5444 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3047 u124 124),Z6368,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3460,Z6770,(R u65 Z128 65)⟩,⟨Z1102,Z4404,Z7774,Z1102⟩,⟨Z1948,(R (R Z5007 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2557 113),Z5675,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z334,Z3689,Z6985,Z334⟩,⟨Z1344,(R Z4662 u124 124),Z1344,Z1344⟩,⟨Z2083,(R Z5220 u126 126),Z2083,Z2083⟩,⟨Z2752,(R Z5805 u126 126),Z2752,Z2752⟩⟩,⟨⟨Z554,Z3868,Z7362,Z554⟩,⟨(R u29 Z1476 29),(R Z4824 u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2236,Z5335,Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z6036,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z932,(R (R Z4106 u12 12) u76 76),(R (R Z7653 u24 24) u88 88),Z932⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z4942 u12 12) u76 76) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2394 45),(R (R Z5485 u103 103) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3077 u64 64),(R (R Z6449 u24 24) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 (R u93 Z3147 93) 109),(R (R Z6468 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z958,(R (R (R Z4112 u12 12) u76 76) u124 124),(R (R Z7658 u24 24) u88 88),Z958⟩,⟨Z1736,(R (R Z4948 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 Z2409 109),(R Z5492 u126 126),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z147,Z3488,Z6800,Z147⟩,⟨(R Z1117 u24 24),Z4434,Z7780,(R Z1117 u24 24)⟩,⟨Z1956,(R (R (R Z5012 u12 12) u76 76) u100 100),Z1956,Z1956⟩,⟨(R u49 Z2577 49),Z5694,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3710,Z7010,(R Z349 u103 103)⟩,⟨Z1349,(R Z4697 u124 124),Z1349,Z1349⟩,⟨(R u109 Z2116 109),Z5230,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2763,(R Z5817 u103 103),Z2763,Z2763⟩⟩,⟨⟨(R Z559 u76 76),Z3877,Z7375,(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R Z4835 u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2241,(R Z5342 u100 100),Z2241,Z2241⟩,⟨Z2942,Z6064,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3244 128),Z6540,(R u65 Z29 65)⟩,⟨Z985,(R Z4214 u100 100),(R (R Z7680 u24 24) u88 88),Z985⟩,⟨Z1811,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1811,Z1811⟩,⟨(R u80 Z2474 80),(R Z5542 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3534,(R (R Z6827 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1148,Z4496,Z7821,Z1148⟩,⟨Z1975,(R (R Z5028 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u113 Z2615 113),(R (R Z5729 u103 103) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3763,(R (R Z7115 u24 24) u88 88),(R u80 Z381 80)⟩,⟨Z1382,(R (R Z4739 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2170,Z5257,Z2170,Z2170⟩,⟨Z2797,Z5839,Z2797,Z2797⟩⟩,⟨⟨(R Z747 u16 16),Z4016,(R (R Z7508 u24 24) u88 88),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z4865 u100 100) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5373 u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6188 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,Z6616,(R u65 Z63 65)⟩,⟨Z1018,(R Z4275 u100 100),Z7714,Z1018⟩,⟨Z1829,(R (R Z4980 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z5576,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3596,Z6851,Z276⟩,⟨(R Z1198 u88 88),(R Z4566 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2036,(R (R (R Z5044 u12 12) u76 76) u124 124),Z2036,Z2036⟩,⟨Z2652,(R (R Z5762 u100 100) u103 103),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z446 65),Z3820,Z7153,(R u65 Z446 65)⟩,⟨Z1411,Z4772,Z1411,Z1411⟩,⟨Z2189,(R (R Z5290 u103 103) u126 126),Z2189,Z2189⟩,⟨(R Z2837 u103 103),Z5859,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4070 u12 12) u76 76),Z7582,(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 Z1580 93),(R Z4898 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2316 109),(R Z5401 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,Z6260,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,Z6704,(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4352,Z7745,(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R Z4996 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2530 49),(R Z5644 u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z3647,Z6927,Z300⟩,⟨Z1323,(R Z4612 u124 124),Z1323,Z1323⟩,⟨Z2053,(R Z5198 u100 100),Z2053,Z2053⟩,⟨(R u113 Z2720 113),(R (R (R Z5786 u100 100) u124 124) u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3854,(R (R Z7334 u24 24) u88 88),(R Z509 u76 76)⟩,⟨Z1450,(R Z4796 u124 124),Z1450,Z1450⟩,⟨Z2221,(R Z5308 u126 126),Z2221,Z2221⟩,⟨Z2872,(R (R Z5984 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z920,(R (R (R Z4092 u12 12) u76 76) u103 103),(R (R Z7640 u24 24) u88 88),Z920⟩,⟨(R u80 Z1638 80),(R (R Z4931 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2357 109),(R Z5461 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3054,(R (R Z6404 u24 24) u88 88),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3180 u64 64),(R (R Z6484 u24 24) u88 88),(R u1 Z16 1)⟩,⟨Z967,(R (R (R Z4116 u12 12) u76 76) u126 126),(R (R Z7663 u24 24) u88 88),Z967⟩,⟨Z1757,(R (R Z4952 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u109 Z2421 109),(R Z5501 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3496,Z6809,(R Z162 u12 12)⟩,⟨(R Z1121 u24 24),Z4442,Z7798,(R Z1121 u24 24)⟩,⟨Z1962,(R (R (R Z5016 u12 12) u76 76) u100 100),Z1962,Z1962⟩,⟨(R u49 Z2587 49),Z5698,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z3726,(R (R Z7083 u24 24) u88 88),Z353⟩,⟨Z1355,Z4706,Z1355,Z1355⟩,⟨Z2133,(R Z5239 u103 103),Z2133,Z2133⟩,⟨Z2773,(R Z5823 u103 103),Z2773,Z2773⟩⟩,⟨⟨(R Z563 u76 76),Z3881,Z7386,(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R Z4841 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2247,(R Z5349 u124 124),Z2247,Z2247⟩,⟨Z2952,Z6088,Z2952,Z2952⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3298 128),Z6556,Z35⟩,⟨Z991,Z4228,Z7691,Z991⟩,⟨(R Z1815 u100 100),(R (R Z4968 u12 12) u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5550 u100 100),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3543,Z6832,(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z4510,Z7840,(R Z1169 u24 24)⟩,⟨Z1987,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1987,Z1987⟩,⟨Z2628,(R Z5735 u124 124),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z388 80),Z3769,Z7125,(R u80 Z388 80)⟩,⟨Z1395,(R (R (R Z4743 u12 12) u76 76) u103 103),Z1395,Z1395⟩,⟨Z2176,(R (R Z5274 u100 100) u124 124),Z2176,Z2176⟩,⟨Z2807,Z5843,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z756 80),(R Z4040 u124 124),Z7526,(R u80 Z756 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4873 u124 124),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2297 45),(R Z5377 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2997 u126 126),Z6204,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,Z6636,(R u65 Z67 65)⟩,⟨Z1025,Z4294,Z7721,Z1025⟩,⟨Z1833,(R (R Z4984 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z5601,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z283,Z3616,Z6858,Z283⟩,⟨(R u29 Z1255 29),(R (R Z4577 u100 100) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2040,(R (R (R Z5048 u12 12) u76 76) u124 124),Z2040,Z2040⟩,⟨Z2667,(R (R (R Z5766 u100 100) u103 103) u126 126),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3826,(R (R Z7215 u24 24) u88 88),Z459⟩,⟨Z1417,Z4777,Z1417,Z1417⟩,⟨Z2203,(R Z5295 u124 124),Z2203,Z2203⟩,⟨Z2841,(R (R Z5866 u124 124) u126 126),Z2841,Z2841⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4075 u12 12) u76 76),Z7607,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R Z4902 u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2322 109),(R Z5410 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,Z6276,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3397,(R (R Z6736 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R Z4364 u126 126),Z7754,(R u93 Z1076 93)⟩,⟨Z1936,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1936,Z1936⟩,⟨(R u113 Z2550 113),(R (R Z5664 u100 100) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z310,Z3672,(R (R Z6972 u24 24) u88 88),Z310⟩,⟨Z1330,(R Z4628 u103 103),Z1330,Z1330⟩,⟨Z2072,(R Z5206 u126 126),Z2072,Z2072⟩,⟨Z2742,(R Z5791 u103 103),Z2742,Z2742⟩⟩,⟨⟨Z529,Z3858,(R (R Z7338 u24 24) u88 88),Z529⟩,⟨(R u29 Z1468 29),(R Z4811 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2225,Z5314,Z2225,Z2225⟩,⟨(R u128 Z2880 128),Z6000,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z924,(R (R Z4099 u12 12) u76 76),(R (R Z7645 u24 24) u88 88),Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5469 u100 100),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3061,Z6420,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,Z6504,(R u65 Z21 65)⟩,⟨Z971,Z4192,(R (R Z7668 u24 24) u88 88),Z971⟩,⟨(R Z1762 u100 100),(R (R (R Z4956 u12 12) u76 76) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2457 u16 16),(R Z5507 u124 124),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z166 u12 12),Z3503,(R (R Z6819 u24 24) u88 88),(R Z166 u12 12)⟩,⟨Z1139,(R Z4476 u100 100),Z7803,Z1139⟩,⟨Z1966,(R (R (R Z5020 u12 12) u76 76) u100 100),Z1966,Z1966⟩,⟨(R u49 Z2591 49),(R (R Z5709 u100 100) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z366,Z3735,(R (R Z7107 u24 24) u88 88),Z366⟩,⟨Z1359,(R (R Z4724 u124 124) u126 126),Z1359,Z1359⟩,⟨Z2151,(R Z5248 u100 100),Z2151,Z2151⟩,⟨(R Z2782 u126 126),(R Z5827 u103 103),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3885,Z7496,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4853,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2254,Z5358,Z2254,Z2254⟩,⟨Z2961,(R (R Z6124 u24 24) u88 88),Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R (R Z3311 u124 124) u126 126) 128),Z6576,(R u1 Z39 1)⟩,⟨Z998,Z4240,Z7702,Z998⟩,⟨Z1821,(R (R Z4972 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2505 49),(R Z5561 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,Z6840,(R u65 Z233 65)⟩,⟨(R Z1173 u24 24),Z4527,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1999,(R (R Z5036 u12 12) u76 76),Z1999,Z1999⟩,⟨Z2644,(R (R Z5750 u124 124) u126 126),Z2644,Z2644⟩⟩,⟨⟨(R u80 Z397 80),Z3794,Z7138,(R u80 Z397 80)⟩,⟨Z1402,(R (R Z4747 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2180,Z5280,Z2180,Z2180⟩,⟨Z2818,(R Z5848 u126 126),Z2818,Z2818⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4056 u12 12) u76 76),(R (R Z7567 u24 24) u88 88),(R Z776 u77 77)⟩,⟨(R u29 Z1556 29),(R (R Z4880 u103 103) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2301 45),(R Z5381 u100 100),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3003,Z6220,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,Z6656,(R u65 Z71 65)⟩,⟨Z1035,Z4320,Z7734,Z1035⟩,⟨Z1837,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1837,Z1837⟩,⟨Z2522,(R Z5610 u100 100),Z2522,Z2522⟩⟩,⟨⟨(R u78 Z287 78),Z3620,Z6864,(R u78 Z287 78)⟩,⟨(R u93 Z1287 93),(R Z4586 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,(R (R (R Z5052 u12 12) u76 76) u126 126),Z2044,Z2044⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z5776 u100 100) u124 124),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3831,Z7265,(R (R Z485 u12 12) u14 14)⟩,⟨Z1424,(R Z4782 u126 126),Z1424,Z1424⟩,⟨Z2210,(R Z5300 u124 124),Z2210,Z2210⟩,⟨(R (R Z2862 u24 24) u64 64),Z5910,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4081 u12 12) u76 76) u100 100),Z7618,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2329,Z5426,Z2329,Z2329⟩,⟨Z3044,(R (R Z6356 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,Z6759,(R u65 Z125 65)⟩,⟨Z1091,(R Z4384 u100 100),Z7771,Z1091⟩,⟨Z1945,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2554 113),(R (R Z5669 u100 100) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z323,Z3680,(R (R Z6977 u24 24) u88 88),Z323⟩,⟨Z1341,(R (R Z4644 u103 103) u126 126),Z1341,Z1341⟩,⟨(R Z2080 u103 103),Z5216,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2749,Z5797,Z2749,Z2749⟩⟩,⟨⟨Z538,Z3863,Z7350,Z538⟩,⟨(R u29 Z1473 29),Z4820,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2233,Z5322,Z2233,Z2233⟩,⟨(R u49 Z2895 49),Z6016,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z929,(R (R Z4103 u12 12) u76 76),(R (R Z7649 u24 24) u88 88),Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4939 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2385 45),Z5476,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3068,Z6436,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),Z6520,(R u65 Z25 65)⟩,⟨Z981,Z4202,(R (R Z7674 u24 24) u88 88),Z981⟩,⟨Z1786,(R (R Z4960 u12 12) u76 76),Z1786,Z1786⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5529 u124 124),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z188 u76 76),Z3525,(R (R Z6823 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R Z1144 u88 88),(R Z4483 u103 103),Z7809,(R Z1144 u88 88)⟩,⟨Z1971,(R (R Z5024 u12 12) u76 76),Z1971,Z1971⟩,⟨(R u113 Z2605 113),(R Z5722 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3759,(R (R Z7111 u24 24) u88 88),(R (R Z377 u16 16) u24 24)⟩,⟨Z1370,(R (R Z4735 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2159,Z5252,Z2159,Z2159⟩,⟨(R Z2786 u126 126),(R Z5831 u103 103),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3984,(R (R Z7504 u24 24) u88 88),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1505 29),(R (R Z4860 u100 100) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2265 u12 12),(R Z5365 u103 103),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2967,Z6156,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R Z3315 u124 124) 128),Z6592,(R u1 Z43 1)⟩,⟨Z1005,(R Z4248 u126 126),Z7707,Z1005⟩,⟨Z1825,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1825,Z1825⟩,⟨(R u113 Z2509 113),(R Z5570 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z251,Z3585,Z6845,Z251⟩,⟨Z1193,(R (R Z4558 u100 100) u103 103),Z1193,Z1193⟩,⟨Z2032,(R (R (R Z5040 u12 12) u76 76) u126 126),Z2032,Z2032⟩,⟨Z2648,(R Z5757 u100 100),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z420 1),Z3800,Z7147,(R u1 Z420 1)⟩,⟨Z1407,Z4768,Z1407,Z1407⟩,⟨Z2185,(R Z5286 u103 103),Z2185,Z2185⟩,⟨Z2831,(R Z5854 u124 124),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4064 u12 12) u76 76),(R (R Z7571 u24 24) u88 88),(R u80 Z811 80)⟩,⟨(R u29 Z1566 29),(R Z4887 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2312 45),(R (R Z5394 u103 103) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3011,Z6244,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,Z6676,(R u1 Z91 1)⟩,⟨Z1039,Z4336,Z7738,Z1039⟩,⟨(R u45 Z1880 45),(R (R (R Z4992 u12 12) u76 76) u100 100),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2526 49),(R Z5627 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3641,Z6874,(R u78 Z291 78)⟩,⟨Z1304,Z4602,Z1304,Z1304⟩,⟨Z2048,(R (R (R Z5056 u12 12) u76 76) u126 126),Z2048,Z2048⟩,⟨(R u113 Z2708 113),(R (R Z5780 u100 100) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z502 78),Z3847,(R (R Z7320 u24 24) u88 88),(R u78 Z502 78)⟩,⟨(R Z1437 u12 12),Z4788,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2217,(R Z5304 u124 124),Z2217,Z2217⟩,⟨Z2867,Z5964,Z2867,Z2867⟩⟩,⟨⟨Z883,(R (R Z4088 u12 12) u76 76),(R (R Z7636 u24 24) u88 88),Z883⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4927 u12 12) u76 76) u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2334 45),Z5449,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3048 u124 124),Z6376,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3462,Z6774,(R u65 Z129 65)⟩,⟨Z1105,(R Z4412 u124 124),Z7776,Z1105⟩,⟨Z1950,(R (R Z5008 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u113 Z2558 113),(R Z5682 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z340,Z3690,Z6987,Z340⟩,⟨Z1345,(R Z4666 u126 126),Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z5222,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2754,Z5807,Z2754,Z2754⟩⟩,⟨⟨Z555,Z3873,Z7364,Z555⟩,⟨(R u29 Z1477 29),Z4825,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2237,(R Z5337 u124 124),Z2237,Z2237⟩,⟨(R u113 Z2928 113),Z6040,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z933,(R (R Z4108 u12 12) u76 76),(R (R Z7654 u24 24) u88 88),Z933⟩,⟨Z1712,(R (R Z4943 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u45 Z2395 45),(R (R Z5486 u103 103) u126 126),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3078 u64 64),(R (R Z6452 u24 24) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37385 ok37385)
